module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Functoriality of internal ring objects

This module lifts braided monoidal functors between cartesian monoidal categories to their
categories of internal ring objects.  In particular, every finite-product-preserving functor
acts canonically on internal rings once equipped with the canonical cartesian monoidal data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.AddMonObj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided]

/-- The additive-group structure on the image of an internal ring. -/
noncomputable abbrev mapRingAddGrpObj (R : RingObjCat C) : AddGrpObj (F.obj R.X) :=
  (F.mapAddGrp.obj ⟨R.X⟩).addGrp

/-- The multiplicative-monoid structure on the image of an internal ring. -/
noncomputable abbrev mapRingMonObj (R : RingObjCat C) : MonObj (F.obj R.X) :=
  (F.mapMon.obj ⟨R.X⟩).mon

/-- The addition on the image of an internal ring. -/
noncomputable abbrev mapRingAdd (R : RingObjCat C) :
    F.obj R.X ⊗ F.obj R.X ⟶ F.obj R.X :=
  @AddMonObj.add D _ _ _ (mapRingAddGrpObj F R).toAddMonObj

/-- The multiplication on the image of an internal ring. -/
noncomputable abbrev mapRingMul (R : RingObjCat C) :
    F.obj R.X ⊗ F.obj R.X ⟶ F.obj R.X :=
  @MonObj.mul D _ _ _ (mapRingMonObj F R)

/-- The image additive law remains commutative. -/
theorem mapRing_isCommAddMonObj (R : RingObjCat C) :
    @IsCommAddMonObj D _ _ _ (F.obj R.X) (mapRingAddGrpObj F R).toAddMonObj := by
  constructor
  change (β_ (F.obj R.X) (F.obj R.X)).hom ≫
      (LaxMonoidal.μ F R.X R.X ≫ F.map σ) = LaxMonoidal.μ F R.X R.X ≫ F.map σ
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
    IsCommAddMonObj.add_comm]

/-- A braided monoidal functor preserves the left distributivity law of an internal ring. -/
theorem mapRing_mul_add (R : RingObjCat C) :
    F.obj R.X ◁ mapRingAdd F R ≫ mapRingMul F R =
      lift ((F.obj R.X ◁ fst _ _) ≫ mapRingMul F R)
          ((F.obj R.X ◁ snd _ _) ≫ mapRingMul F R) ≫
        mapRingAdd F R := by
  change F.obj R.X ◁ (LaxMonoidal.μ F R.X R.X ≫ F.map σ) ≫
      (LaxMonoidal.μ F R.X R.X ≫ F.map μ) =
    lift ((F.obj R.X ◁ fst _ _) ≫ (LaxMonoidal.μ F R.X R.X ≫ F.map μ))
      ((F.obj R.X ◁ snd _ _) ≫ (LaxMonoidal.μ F R.X R.X ≫ F.map μ)) ≫
        (LaxMonoidal.μ F R.X R.X ≫ F.map σ)
  let q := OplaxMonoidal.δ F R.X (R.X ⊗ R.X) ≫
    (F.obj R.X ◁ OplaxMonoidal.δ F R.X R.X)
  haveI : IsIso q := by
    dsimp [q]
    infer_instance
  apply (cancel_epi q).1
  have hsplit := MonoidalCategory.whiskerLeft_comp (F.obj R.X)
    (LaxMonoidal.μ F R.X R.X) (F.map σ)
  rw [hsplit]
  dsimp [q]
  simp only [Category.assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  have hf :
      OplaxMonoidal.δ F R.X (R.X ⊗ R.X) ≫
          (F.obj R.X ◁ OplaxMonoidal.δ F R.X R.X) ≫
            (F.obj R.X ◁ fst (F.obj R.X) (F.obj R.X)) ≫
              LaxMonoidal.μ F R.X R.X ≫ F.map μ =
        F.map ((R.X ◁ fst R.X R.X) ≫ μ) := by
    have hw := (MonoidalCategory.whiskerLeft_comp (F.obj R.X)
      (OplaxMonoidal.δ F R.X R.X) (fst (F.obj R.X) (F.obj R.X))).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X R.X ≫ F.map μ) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F R.X (R.X ⊗ R.X) ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_fst]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerLeft]
    simp only [Category.assoc]
  have hs :
      OplaxMonoidal.δ F R.X (R.X ⊗ R.X) ≫
          (F.obj R.X ◁ OplaxMonoidal.δ F R.X R.X) ≫
            (F.obj R.X ◁ snd (F.obj R.X) (F.obj R.X)) ≫
              LaxMonoidal.μ F R.X R.X ≫ F.map μ =
        F.map ((R.X ◁ snd R.X R.X) ≫ μ) := by
    have hw := (MonoidalCategory.whiskerLeft_comp (F.obj R.X)
      (OplaxMonoidal.δ F R.X R.X) (snd (F.obj R.X) (F.obj R.X))).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X R.X ≫ F.map μ) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F R.X (R.X ⊗ R.X) ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_snd]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerLeft]
    simp only [Category.assoc]
  rw [hf, hs]
  rw [Functor.Monoidal.lift_μ_assoc]
  simp only [Category.assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc]
  have hleft := congrArg (fun t => t ≫ F.map μ)
    (Functor.Monoidal.map_whiskerLeft F R.X σ).symm
  simp only [Category.assoc] at hleft
  rw [hleft]
  have h := congrArg F.map R.ringObj.mul_add
  simpa only [q, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.map_comp,
    ← Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.lift_μ,
    Functor.Monoidal.whiskerLeft_δ_μ, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
    CartesianMonoidalCategory.comp_lift, Functor.OplaxMonoidal.δ_fst,
    Functor.OplaxMonoidal.δ_snd] using h

/-- A braided monoidal functor preserves the right distributivity law of an internal ring. -/
theorem mapRing_add_mul (R : RingObjCat C) :
    mapRingAdd F R ▷ F.obj R.X ≫ mapRingMul F R =
      lift (fst _ _ ▷ F.obj R.X ≫ mapRingMul F R)
          (snd _ _ ▷ F.obj R.X ≫ mapRingMul F R) ≫
        mapRingAdd F R := by
  change (LaxMonoidal.μ F R.X R.X ≫ F.map σ) ▷ F.obj R.X ≫
      (LaxMonoidal.μ F R.X R.X ≫ F.map μ) =
    lift (fst (F.obj R.X) (F.obj R.X) ▷ F.obj R.X ≫
        (LaxMonoidal.μ F R.X R.X ≫ F.map μ))
      (snd (F.obj R.X) (F.obj R.X) ▷ F.obj R.X ≫
        (LaxMonoidal.μ F R.X R.X ≫ F.map μ)) ≫
      (LaxMonoidal.μ F R.X R.X ≫ F.map σ)
  let q := OplaxMonoidal.δ F (R.X ⊗ R.X) R.X ≫
    (OplaxMonoidal.δ F R.X R.X ▷ F.obj R.X)
  haveI : IsIso q := by
    dsimp [q]
    infer_instance
  apply (cancel_epi q).1
  have hsplit := MonoidalCategory.comp_whiskerRight
    (LaxMonoidal.μ F R.X R.X) (F.map σ) (F.obj R.X)
  rw [hsplit]
  dsimp [q]
  simp only [Category.assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  have hf :
      OplaxMonoidal.δ F (R.X ⊗ R.X) R.X ≫
          (OplaxMonoidal.δ F R.X R.X ▷ F.obj R.X) ≫
            (fst (F.obj R.X) (F.obj R.X) ▷ F.obj R.X) ≫
              LaxMonoidal.μ F R.X R.X ≫ F.map μ =
        F.map ((fst R.X R.X ▷ R.X) ≫ μ) := by
    have hw := (MonoidalCategory.comp_whiskerRight
      (OplaxMonoidal.δ F R.X R.X) (fst (F.obj R.X) (F.obj R.X))
      (F.obj R.X)).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X R.X ≫ F.map μ) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F (R.X ⊗ R.X) R.X ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_fst]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc]
  have hs :
      OplaxMonoidal.δ F (R.X ⊗ R.X) R.X ≫
          (OplaxMonoidal.δ F R.X R.X ▷ F.obj R.X) ≫
            (snd (F.obj R.X) (F.obj R.X) ▷ F.obj R.X) ≫
              LaxMonoidal.μ F R.X R.X ≫ F.map μ =
        F.map ((snd R.X R.X ▷ R.X) ≫ μ) := by
    have hw := (MonoidalCategory.comp_whiskerRight
      (OplaxMonoidal.δ F R.X R.X) (snd (F.obj R.X) (F.obj R.X))
      (F.obj R.X)).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X R.X ≫ F.map μ) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F (R.X ⊗ R.X) R.X ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_snd]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc]
  rw [hf, hs]
  rw [Functor.Monoidal.lift_μ_assoc]
  simp only [Category.assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc]
  have hright := congrArg (fun t => t ≫ F.map μ)
    (Functor.Monoidal.map_whiskerRight F σ R.X).symm
  simp only [Category.assoc] at hright
  rw [hright]
  have h := congrArg F.map R.ringObj.add_mul
  simpa only [q, Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight_assoc, Functor.map_comp,
    Functor.Monoidal.lift_μ, Functor.Monoidal.whiskerRight_δ_μ,
    Functor.Monoidal.whiskerRight_δ_μ_assoc, CartesianMonoidalCategory.comp_lift,
    Functor.OplaxMonoidal.δ_fst, Functor.OplaxMonoidal.δ_snd] using h

/-- The internal ring structure carried by the image of an internal ring under a braided
monoidal functor. -/
@[implicit_reducible]
noncomputable def mapRingObj (R : RingObjCat C) : RingObj (F.obj R.X) where
  toAddGrpObj := mapRingAddGrpObj F R
  toIsCommAddMonObj := mapRing_isCommAddMonObj F R
  toMonObj := mapRingMonObj F R
  mul_add := mapRing_mul_add F R
  add_mul := mapRing_add_mul F R

/-- A braided monoidal functor takes morphisms of internal rings to morphisms of internal
rings. -/
theorem mapRing_isRingHom {R S : RingObjCat C} (f : R ⟶ S) :
    @IsRingHom D _ _ (F.obj R.X) (F.obj S.X)
      (mapRingAddGrpObj F R).toAddMonObj (mapRingAddGrpObj F S).toAddMonObj
      (mapRingMonObj F R) (mapRingMonObj F S) (F.map f.hom) := by
  exact {
    zero_hom := IsAddMonHom.zero_hom (F.map f.hom)
    add_hom := IsAddMonHom.add_hom (F.map f.hom)
    one_hom := IsMonHom.one_hom (F.map f.hom)
    mul_hom := IsMonHom.mul_hom (F.map f.hom) }

/-- The internal ring object obtained by applying a braided monoidal functor. -/
noncomputable def mapRingObject (R : RingObjCat C) : RingObjCat D where
  X := F.obj R.X
  ringObj := mapRingObj F R

/-- The internal-ring morphism obtained by applying a braided monoidal functor. -/
noncomputable def mapRingMap {R S : RingObjCat C} (f : R ⟶ S) :
    mapRingObject F R ⟶ mapRingObject F S where
  hom := F.map f.hom
  isRingHom := mapRing_isRingHom F f

/-- Mapping internal rings preserves identity morphisms. -/
theorem mapRing_map_id (R : RingObjCat C) :
    mapRingMap F (𝟙 R) = 𝟙 (mapRingObject F R) := by
  ext
  change F.map (𝟙 R.X) = 𝟙 (F.obj R.X)
  simp

/-- Mapping internal rings preserves composition of morphisms. -/
theorem mapRing_map_comp {R S T : RingObjCat C} (f : R ⟶ S) (g : S ⟶ T) :
    mapRingMap F (f ≫ g) = mapRingMap F f ≫ mapRingMap F g := by
  ext
  change F.map (f.hom ≫ g.hom) = F.map f.hom ≫ F.map g.hom
  simp

/-- The functor on internal rings induced by a braided monoidal functor. -/
noncomputable def mapRing : RingObjCat C ⥤ RingObjCat D where
  obj := mapRingObject F
  map := mapRingMap F
  map_id := mapRing_map_id F
  map_comp := mapRing_map_comp F

/-- Forgetting the internal ring structure after `mapRing` recovers the original functor on
underlying objects. -/
noncomputable def mapRingForgetIso :
    mapRing F ⋙ RingObjCat.forget D ≅ RingObjCat.forget C ⋙ F :=
  Iso.refl _

namespace MapRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

/-- A component of a natural transformation between braided monoidal functors preserves the
internal-ring operations. -/
theorem natAppIsRingHom (α : F ⟶ G) (R : RingObjCat C) :
    @IsRingHom D _ _ (F.obj R.X) (G.obj R.X)
      (mapRingAddGrpObj F R).toAddMonObj (mapRingAddGrpObj G R).toAddMonObj
      (mapRingMonObj F R) (mapRingMonObj G R) (α.app R.X) := by
  letI := NatTrans.IsMonoidal.of_cartesianMonoidalCategory F G α
  let hA := (Functor.mapAddGrpNatTrans α).app (AddGrp.mk R.X)
  let hM := (Functor.mapMonNatTrans α).app (Mon.mk R.X)
  have ha : @IsAddMonHom D _ _ (F.obj R.X) (G.obj R.X)
      (mapRingAddGrpObj F R).toAddMonObj (mapRingAddGrpObj G R).toAddMonObj
      (α.app R.X) := by
    change IsAddMonHom hA.hom.hom
    exact hA.hom.isAddMonHom_hom
  have hm : @IsMonHom D _ _ (F.obj R.X) (G.obj R.X)
      (mapRingMonObj F R) (mapRingMonObj G R) (α.app R.X) := by
    change IsMonHom hM.hom
    exact hM.isMonHom_hom
  exact { toIsAddMonHom := ha, toIsMonHom := hm }

/-- The component on an internal ring of the lift of a monoidal natural transformation. -/
noncomputable def natApp (α : F ⟶ G) (R : RingObjCat C) :
    mapRingObject F R ⟶ mapRingObject G R where
  hom := α.app R.X
  isRingHom := natAppIsRingHom α R

/-- The lifted components of a natural transformation are natural on internal rings. -/
theorem natNaturality (α : F ⟶ G) {R S : RingObjCat C} (f : R ⟶ S) :
    (mapRing F).map f ≫ natApp α S = natApp α R ≫ (mapRing G).map f := by
  ext
  change F.map f.hom ≫ α.app S.X = α.app R.X ≫ G.map f.hom
  exact α.naturality f.hom

end MapRing

/-- A natural transformation between braided monoidal functors lifts to internal rings. -/
noncomputable def mapRingNatTrans {F G : C ⥤ D} [F.Braided] [G.Braided] (α : F ⟶ G) :
    mapRing F ⟶ mapRing G where
  app := MapRing.natApp α
  naturality := fun {R S} f ↦ MapRing.natNaturality α (R := R) (S := S) f

namespace MapRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

/-- The lifted natural transformations associated to the two directions of a natural
isomorphism compose to the identity on its source. -/
theorem natIsoHomInvId (e : F ≅ G) :
    mapRingNatTrans e.hom ≫ mapRingNatTrans e.inv = 𝟙 (mapRing F) := by
  ext R
  change e.hom.app R.X ≫ e.inv.app R.X = 𝟙 (F.obj R.X)
  exact e.hom_inv_id_app R.X

/-- The lifted natural transformations associated to the two directions of a natural
isomorphism compose to the identity on its target. -/
theorem natIsoInvHomId (e : F ≅ G) :
    mapRingNatTrans e.inv ≫ mapRingNatTrans e.hom = 𝟙 (mapRing G) := by
  ext R
  change e.inv.app R.X ≫ e.hom.app R.X = 𝟙 (G.obj R.X)
  exact e.inv_hom_id_app R.X

end MapRing

/-- A natural isomorphism between braided monoidal functors lifts to internal rings. -/
noncomputable def mapRingNatIso {F G : C ⥤ D} [F.Braided] [G.Braided] (e : F ≅ G) :
    mapRing F ≅ mapRing G where
  hom := mapRingNatTrans e.hom
  inv := mapRingNatTrans e.inv
  hom_inv_id := MapRing.natIsoHomInvId e
  inv_hom_id := MapRing.natIsoInvHomId e

namespace MapRingAdjunction

variable {F : C ⥤ D} [F.Braided] {G : D ⥤ C} [G.Braided]
variable (adj : F ⊣ G)

/-- The adjunct of an internal-ring morphism is again an internal-ring morphism. -/
theorem homIsRingHom {R : RingObjCat C} {S : RingObjCat D}
    (h : mapRingObject F R ⟶ S) :
    @IsRingHom C _ _ R.X (G.obj S.X)
      R.ringObj.toAddGrpObj.toAddMonObj (mapRingAddGrpObj G S).toAddMonObj
      R.ringObj.toMonObj (mapRingMonObj G S)
      (adj.homEquiv R.X S.X h.hom) := by
  let idInv' : R ⟶ mapRingObject (𝟭 C) R := {
    hom := 𝟙 R.X
    isRingHom := (show @IsRingHom C _ _ R.X ((𝟭 C).obj R.X)
        R.ringObj.toAddGrpObj.toAddMonObj (mapRingAddGrpObj (𝟭 C) R).toAddMonObj
        R.ringObj.toMonObj (mapRingMonObj (𝟭 C) R) (𝟙 R.X) from by
      exact {
        zero_hom := by
          have hz :
              @AddMonObj.zero C _ _ ((𝟭 C).obj R.X)
                  (mapRingAddGrpObj (𝟭 C) R).toAddMonObj =
                𝟙 (𝟙_ C) ≫
                  @AddMonObj.zero C _ _ R.X R.ringObj.toAddGrpObj.toAddMonObj := by
            exact Functor.mapAddGrp_id_zero (⟨R.X⟩ : AddGrp C)
          conv_rhs => rw [hz]
          simp
        add_hom := by
          have ha :
              @AddMonObj.add C _ _ ((𝟭 C).obj R.X)
                  (mapRingAddGrpObj (𝟭 C) R).toAddMonObj =
                𝟙 (R.X ⊗ R.X) ≫
                  @AddMonObj.add C _ _ R.X R.ringObj.toAddGrpObj.toAddMonObj := by
            exact Functor.mapAddGrp_id_add (⟨R.X⟩ : AddGrp C)
          conv_rhs => rw [ha]
          simp
        one_hom := by
          have ho :
              @MonObj.one C _ _ ((𝟭 C).obj R.X)
                  (mapRingMonObj (𝟭 C) R) =
                𝟙 (𝟙_ C) ≫ @MonObj.one C _ _ R.X R.ringObj.toMonObj := by
            exact Functor.id_mapMon_one (⟨R.X⟩ : Mon C)
          conv_rhs => rw [ho]
          simp
        mul_hom := by
          have hm :
              @MonObj.mul C _ _ ((𝟭 C).obj R.X)
                  (mapRingMonObj (𝟭 C) R) =
                𝟙 (R.X ⊗ R.X) ≫
                  @MonObj.mul C _ _ R.X R.ringObj.toMonObj := by
            exact Functor.id_mapMon_mul (⟨R.X⟩ : Mon C)
          conv_rhs => rw [hm]
          simp }) }
  let unit' : mapRingObject (𝟭 C) R ⟶ mapRingObject (F ⋙ G) R := {
    hom := adj.unit.app R.X
    isRingHom := MapRing.natAppIsRingHom adj.unit R }
  let comp' : mapRingObject (F ⋙ G) R ⟶ mapRingObject G (mapRingObject F R) := {
    hom := 𝟙 (G.obj (F.obj R.X))
    isRingHom := by
      exact {
        zero_hom := by
          change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)
          rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        add_hom := by
          change (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
            (𝟙 _ ⊗ₘ 𝟙 _) ≫
              (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _))
          rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
            MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        one_hom := by
          change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)
          rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        mul_hom := by
          change (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
            (𝟙 _ ⊗ₘ 𝟙 _) ≫
              (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _))
          rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
            MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
          simp only [Functor.map_comp, Category.assoc]
          rfl } }
  let H : R ⟶ mapRingObject G S := idInv' ≫ unit' ≫ comp' ≫ mapRingMap G h
  have hh := H.isRingHom
  have heq : H.hom = adj.homEquiv R.X S.X h.hom := by
    change 𝟙 ((𝟭 C).obj R.X) ≫ adj.unit.app R.X ≫
      𝟙 ((F ⋙ G).obj R.X) ≫ G.map h.hom = _
    rw [← Category.assoc, Category.id_comp, ← Category.assoc, Category.comp_id]
    simp only [Adjunction.homEquiv_unit]
    rfl
  rw [← heq]
  exact hh

/-- Apply the underlying adjunction to an internal-ring morphism. -/
noncomputable def hom {R : RingObjCat C} {S : RingObjCat D}
    (h : mapRingObject F R ⟶ S) : R ⟶ mapRingObject G S where
  hom := adj.homEquiv R.X S.X h.hom
  isRingHom := homIsRingHom adj h

/-- The inverse adjunct of an internal-ring morphism is again an internal-ring morphism. -/
theorem invIsRingHom {R : RingObjCat C} {S : RingObjCat D}
    (h : R ⟶ mapRingObject G S) :
    @IsRingHom D _ _ (F.obj R.X) S.X
      (mapRingAddGrpObj F R).toAddMonObj S.ringObj.toAddGrpObj.toAddMonObj
      (mapRingMonObj F R) S.ringObj.toMonObj
      ((adj.homEquiv R.X S.X).symm h.hom) := by
  let mapF' : mapRingObject F R ⟶ mapRingObject F (mapRingObject G S) := {
    hom := F.map h.hom
    isRingHom := mapRing_isRingHom F h }
  let compInv' : mapRingObject F (mapRingObject G S) ⟶ mapRingObject (G ⋙ F) S := {
    hom := 𝟙 (F.obj (G.obj S.X))
    isRingHom := by
      exact {
        zero_hom := by
          change (Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε G ≫ G.map _)) ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε (G ⋙ F) ≫ (G ⋙ F).map _
          rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        add_hom := by
          change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (Functor.LaxMonoidal.μ G _ _ ≫ G.map _)) ≫ 𝟙 _ =
            (𝟙 _ ⊗ₘ 𝟙 _) ≫
              (Functor.LaxMonoidal.μ (G ⋙ F) _ _ ≫ (G ⋙ F).map _)
          rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
            MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        one_hom := by
          change (Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε G ≫ G.map _)) ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε (G ⋙ F) ≫ (G ⋙ F).map _
          rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
          simp only [Functor.map_comp, Category.assoc]
          rfl
        mul_hom := by
          change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (Functor.LaxMonoidal.μ G _ _ ≫ G.map _)) ≫ 𝟙 _ =
            (𝟙 _ ⊗ₘ 𝟙 _) ≫
              (Functor.LaxMonoidal.μ (G ⋙ F) _ _ ≫ (G ⋙ F).map _)
          rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
            MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
          simp only [Functor.map_comp, Category.assoc]
          rfl } }
  let counit' : mapRingObject (G ⋙ F) S ⟶ mapRingObject (𝟭 D) S := {
    hom := adj.counit.app S.X
    isRingHom := MapRing.natAppIsRingHom adj.counit S }
  let idHom' : mapRingObject (𝟭 D) S ⟶ S := {
    hom := 𝟙 S.X
    isRingHom := by
      exact {
        zero_hom := by
          change (𝟙 (𝟙_ D) ≫ ζ[S.X]) ≫ 𝟙 S.X = ζ[S.X]
          simp
        add_hom := by
          change (𝟙 (S.X ⊗ S.X) ≫ σ[S.X]) ≫ 𝟙 S.X =
            (𝟙 S.X ⊗ₘ 𝟙 S.X) ≫ σ[S.X]
          simp
        one_hom := by
          change (𝟙 (𝟙_ D) ≫ η[S.X]) ≫ 𝟙 S.X = η[S.X]
          simp
        mul_hom := by
          change (𝟙 (S.X ⊗ S.X) ≫ μ[S.X]) ≫ 𝟙 S.X =
            (𝟙 S.X ⊗ₘ 𝟙 S.X) ≫ μ[S.X]
          simp } }
  let H : mapRingObject F R ⟶ S := mapF' ≫ compInv' ≫ counit' ≫ idHom'
  have hh := H.isRingHom
  have heq : H.hom = (adj.homEquiv R.X S.X).symm h.hom := by
    change F.map h.hom ≫ 𝟙 (F.obj (mapRingObject G S).X) ≫
      adj.counit.app S.X ≫ 𝟙 ((𝟭 D).obj S.X) = _
    rw [← Category.assoc]
    rw [Category.comp_id]
    rw [Category.comp_id]
    simp only [Adjunction.homEquiv_counit]
    rfl
  rw [← heq]
  exact hh

/-- Apply the inverse underlying adjunction to an internal-ring morphism. -/
noncomputable def inv {R : RingObjCat C} {S : RingObjCat D}
    (h : R ⟶ mapRingObject G S) : mapRingObject F R ⟶ S where
  hom := (adj.homEquiv R.X S.X).symm h.hom
  isRingHom := invIsRingHom adj h

/-- Taking an adjunct and then its inverse recovers the original internal-ring morphism. -/
theorem leftInv {R : RingObjCat C} {S : RingObjCat D}
    (h : mapRingObject F R ⟶ S) : inv adj (hom adj h) = h := by
  apply RingObjCat.hom_ext
  change (adj.homEquiv R.X S.X).symm ((adj.homEquiv R.X S.X) h.hom) = h.hom
  exact (adj.homEquiv R.X S.X).symm_apply_apply h.hom

/-- Taking an inverse adjunct and then its adjunct recovers the original internal-ring
morphism. -/
theorem rightInv {R : RingObjCat C} {S : RingObjCat D}
    (h : R ⟶ mapRingObject G S) : hom adj (inv adj h) = h := by
  apply RingObjCat.hom_ext
  change (adj.homEquiv R.X S.X) ((adj.homEquiv R.X S.X).symm h.hom) = h.hom
  exact (adj.homEquiv R.X S.X).apply_symm_apply h.hom

/-- The hom-set equivalence on internal rings induced by an adjunction of braided functors. -/
noncomputable def homEquiv (R : RingObjCat C) (S : RingObjCat D) :
    (mapRingObject F R ⟶ S) ≃ (R ⟶ mapRingObject G S) where
  toFun := hom adj
  invFun := inv adj
  left_inv := leftInv adj
  right_inv := rightInv adj

/-- The internal-ring hom-set equivalence is natural in its source. -/
theorem naturalityLeftSymm {R' R : RingObjCat C} {S : RingObjCat D}
    (f : R' ⟶ R) (g : R ⟶ mapRingObject G S) :
    inv adj (f ≫ g) = mapRingMap F f ≫ inv adj g := by
  apply RingObjCat.hom_ext
  change (adj.homEquiv R'.X S.X).symm (f.hom ≫ g.hom) =
    F.map f.hom ≫ (adj.homEquiv R.X S.X).symm g.hom
  exact adj.homEquiv_naturality_left_symm f.hom g.hom

/-- The internal-ring hom-set equivalence is natural in its target. -/
theorem naturalityRight {R : RingObjCat C} {S S' : RingObjCat D}
    (f : mapRingObject F R ⟶ S) (g : S ⟶ S') :
    hom adj (f ≫ g) = hom adj f ≫ mapRingMap G g := by
  apply RingObjCat.hom_ext
  change (adj.homEquiv R.X S'.X) (f.hom ≫ g.hom) =
    (adj.homEquiv R.X S.X) f.hom ≫ G.map g.hom
  exact adj.homEquiv_naturality_right f.hom g.hom

end MapRingAdjunction

/-- An adjunction between braided functors induces an adjunction on internal rings. -/
noncomputable def mapRingAdjunction {F : C ⥤ D} [F.Braided]
    {G : D ⥤ C} [G.Braided] (adj : F ⊣ G) : mapRing F ⊣ mapRing G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := MapRingAdjunction.homEquiv adj
      homEquiv_naturality_left_symm := MapRingAdjunction.naturalityLeftSymm adj
      homEquiv_naturality_right := MapRingAdjunction.naturalityRight adj }

namespace MapRing

/-- The identity on the underlying object is an internal-ring morphism from the image under the
identity functor. -/
theorem idHomIsRingHom (R : RingObjCat C) :
    @IsRingHom C _ _ ((𝟭 C).obj R.X) R.X
      (mapRingAddGrpObj (𝟭 C) R).toAddMonObj R.ringObj.toAddGrpObj.toAddMonObj
      (mapRingMonObj (𝟭 C) R) R.ringObj.toMonObj (𝟙 R.X) := by
  exact {
    zero_hom := by
      change (𝟙 (𝟙_ C) ≫ ζ[R.X]) ≫ 𝟙 R.X = ζ[R.X]
      simp
    add_hom := by
      change (𝟙 (R.X ⊗ R.X) ≫ σ[R.X]) ≫ 𝟙 R.X =
        (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ σ[R.X]
      simp
    one_hom := by
      change (𝟙 (𝟙_ C) ≫ η[R.X]) ≫ 𝟙 R.X = η[R.X]
      simp
    mul_hom := by
      change (𝟙 (R.X ⊗ R.X) ≫ μ[R.X]) ≫ 𝟙 R.X =
        (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ μ[R.X]
      simp }

/-- The forward component of the identity comparison for mapped internal rings. -/
noncomputable def idHom (R : RingObjCat C) : mapRingObject (𝟭 C) R ⟶ R where
  hom := 𝟙 R.X
  isRingHom := idHomIsRingHom R

/-- The identity on the underlying object is an internal-ring morphism into the image under the
identity functor. -/
theorem idInvIsRingHom (R : RingObjCat C) :
    @IsRingHom C _ _ R.X ((𝟭 C).obj R.X)
      R.ringObj.toAddGrpObj.toAddMonObj (mapRingAddGrpObj (𝟭 C) R).toAddMonObj
      R.ringObj.toMonObj (mapRingMonObj (𝟭 C) R) (𝟙 R.X) := by
  exact {
    zero_hom := by
      have hz :
          @AddMonObj.zero C _ _ ((𝟭 C).obj R.X)
              (mapRingAddGrpObj (𝟭 C) R).toAddMonObj =
            𝟙 (𝟙_ C) ≫
              @AddMonObj.zero C _ _ R.X R.ringObj.toAddGrpObj.toAddMonObj := by
        exact Functor.mapAddGrp_id_zero (⟨R.X⟩ : AddGrp C)
      conv_rhs => rw [hz]
      simp
    add_hom := by
      have ha :
          @AddMonObj.add C _ _ ((𝟭 C).obj R.X)
              (mapRingAddGrpObj (𝟭 C) R).toAddMonObj =
            𝟙 (R.X ⊗ R.X) ≫
              @AddMonObj.add C _ _ R.X R.ringObj.toAddGrpObj.toAddMonObj := by
        exact Functor.mapAddGrp_id_add (⟨R.X⟩ : AddGrp C)
      conv_rhs => rw [ha]
      simp
    one_hom := by
      have ho :
          @MonObj.one C _ _ ((𝟭 C).obj R.X)
              (mapRingMonObj (𝟭 C) R) =
            𝟙 (𝟙_ C) ≫ @MonObj.one C _ _ R.X R.ringObj.toMonObj := by
        exact Functor.id_mapMon_one (⟨R.X⟩ : Mon C)
      conv_rhs => rw [ho]
      simp
    mul_hom := by
      have hm :
          @MonObj.mul C _ _ ((𝟭 C).obj R.X)
              (mapRingMonObj (𝟭 C) R) =
            𝟙 (R.X ⊗ R.X) ≫
              @MonObj.mul C _ _ R.X R.ringObj.toMonObj := by
        exact Functor.id_mapMon_mul (⟨R.X⟩ : Mon C)
      conv_rhs => rw [hm]
      simp }

/-- The inverse component of the identity comparison for mapped internal rings. -/
noncomputable def idInv (R : RingObjCat C) : R ⟶ mapRingObject (𝟭 C) R where
  hom := 𝟙 R.X
  isRingHom := idInvIsRingHom R

/-- The two component maps of the identity comparison compose to the source identity. -/
theorem idHomInvId (R : RingObjCat C) :
    idHom R ≫ idInv R = 𝟙 (mapRingObject (𝟭 C) R) := by
  ext
  change 𝟙 R.X ≫ 𝟙 R.X = 𝟙 ((𝟭 C).obj R.X)
  simp only [Functor.id_obj, Category.comp_id]

/-- The two component maps of the identity comparison compose to the target identity. -/
theorem idInvHomId (R : RingObjCat C) : idInv R ≫ idHom R = 𝟙 R := by
  ext
  change 𝟙 R.X ≫ 𝟙 R.X = 𝟙 R.X
  simp

/-- The component of the identity comparison for the functor on internal rings. -/
noncomputable def idAppIso (R : RingObjCat C) : mapRingObject (𝟭 C) R ≅ R where
  hom := idHom R
  inv := idInv R
  hom_inv_id := idHomInvId R
  inv_hom_id := idInvHomId R

/-- The components of the identity comparison are natural in the internal ring. -/
theorem idNaturality {R S : RingObjCat C} (f : R ⟶ S) :
    (mapRing (𝟭 C)).map f ≫ (idAppIso S).hom =
      (idAppIso R).hom ≫ (𝟭 (RingObjCat C)).map f := by
  ext
  change (𝟭 C).map f.hom ≫ 𝟙 S.X = 𝟙 R.X ≫ f.hom
  rw [Functor.id_map]
  rw [Category.id_comp]
  exact Category.comp_id f.hom

end MapRing

/-- Mapping internal rings along the identity functor is naturally isomorphic to the identity. -/
noncomputable def mapRingIdIso : mapRing (𝟭 C) ≅ 𝟭 (RingObjCat C) :=
  NatIso.ofComponents MapRing.idAppIso MapRing.idNaturality

namespace MapRing

variable {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E] [BraidedCategory E]
variable (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

/-- The identity on the underlying object is an internal-ring morphism from mapping along a
composite to mapping successively. -/
theorem compHomIsRingHom (R : RingObjCat C) :
    @IsRingHom E _ _ ((F ⋙ G).obj R.X) (G.obj (F.obj R.X))
      (mapRingAddGrpObj (F ⋙ G) R).toAddMonObj
      (mapRingAddGrpObj G (mapRingObject F R)).toAddMonObj
      (mapRingMonObj (F ⋙ G) R) (mapRingMonObj G (mapRingObject F R))
      (𝟙 (G.obj (F.obj R.X))) := by
  exact {
    zero_hom := by
      change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)
      rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    add_hom := by
      change (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _))
      rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
        MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    one_hom := by
      change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)
      rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    mul_hom := by
      change (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _))
      rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
        MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rfl }

/-- The forward component of the composition comparison for mapped internal rings. -/
noncomputable def compHom (R : RingObjCat C) :
    mapRingObject (F ⋙ G) R ⟶ mapRingObject G (mapRingObject F R) where
  hom := 𝟙 (G.obj (F.obj R.X))
  isRingHom := compHomIsRingHom F G R

/-- The identity on the underlying object is an internal-ring morphism from successive mapping
to mapping along a composite. -/
theorem compInvIsRingHom (R : RingObjCat C) :
    @IsRingHom E _ _ (G.obj (F.obj R.X)) ((F ⋙ G).obj R.X)
      (mapRingAddGrpObj G (mapRingObject F R)).toAddMonObj
      (mapRingAddGrpObj (F ⋙ G) R).toAddMonObj
      (mapRingMonObj G (mapRingObject F R)) (mapRingMonObj (F ⋙ G) R)
      (𝟙 (G.obj (F.obj R.X))) := by
  exact {
    zero_hom := by
      change (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _
      rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    add_hom := by
      change (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _)
      rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
        MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    one_hom := by
      change (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map _)) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map _
      rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, Functor.comp_map]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    mul_hom := by
      change (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F _ _ ≫ F.map _)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ (F ⋙ G) _ _ ≫ (F ⋙ G).map _)
      rw [Category.comp_id, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
        MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rfl }

/-- The inverse component of the composition comparison for mapped internal rings. -/
noncomputable def compInv (R : RingObjCat C) :
    mapRingObject G (mapRingObject F R) ⟶ mapRingObject (F ⋙ G) R where
  hom := 𝟙 (G.obj (F.obj R.X))
  isRingHom := compInvIsRingHom F G R

/-- The two component maps of the composition comparison compose to the source identity. -/
theorem compHomInvId (R : RingObjCat C) :
    compHom F G R ≫ compInv F G R = 𝟙 (mapRingObject (F ⋙ G) R) := by
  ext
  change 𝟙 (G.obj (F.obj R.X)) ≫ 𝟙 (G.obj (F.obj R.X)) =
    𝟙 (G.obj (F.obj R.X))
  simp

/-- The two component maps of the composition comparison compose to the target identity. -/
theorem compInvHomId (R : RingObjCat C) :
    compInv F G R ≫ compHom F G R = 𝟙 (mapRingObject G (mapRingObject F R)) := by
  ext
  change 𝟙 (G.obj (F.obj R.X)) ≫ 𝟙 (G.obj (F.obj R.X)) =
    𝟙 (G.obj (F.obj R.X))
  simp

/-- The component of the comparison between mapping along a composite and mapping successively. -/
noncomputable def compAppIso (R : RingObjCat C) :
    mapRingObject (F ⋙ G) R ≅ mapRingObject G (mapRingObject F R) where
  hom := compHom F G R
  inv := compInv F G R
  hom_inv_id := compHomInvId F G R
  inv_hom_id := compInvHomId F G R

/-- The components of the composition comparison are natural in the internal ring. -/
theorem compNaturality {R S : RingObjCat C} (f : R ⟶ S) :
    (mapRing (F ⋙ G)).map f ≫ (compAppIso F G S).hom =
      (compAppIso F G R).hom ≫ (mapRing F ⋙ mapRing G).map f := by
  ext
  change (F ⋙ G).map f.hom ≫ 𝟙 (G.obj (F.obj S.X)) =
    𝟙 (G.obj (F.obj R.X)) ≫ G.map (F.map f.hom)
  rw [Functor.comp_map, Category.id_comp]
  change G.map (F.map f.hom) ≫ 𝟙 (G.obj (F.obj S.X)) = G.map (F.map f.hom)
  exact Category.comp_id _

end MapRing

/-- Mapping internal rings along a composite is naturally isomorphic to mapping successively. -/
noncomputable def mapRingCompIso {E : Type uE} [Category.{vE} E]
    [CartesianMonoidalCategory E] [BraidedCategory E] (F : C ⥤ D) [F.Braided]
    (G : D ⥤ E) [G.Braided] : mapRing (F ⋙ G) ≅ mapRing F ⋙ mapRing G :=
  NatIso.ofComponents (MapRing.compAppIso F G) (MapRing.compNaturality F G)

/-- The canonical functor on internal rings induced by a finite-product-preserving functor.
The canonical braided structure is supplied explicitly, so callers need no local instance. -/
noncomputable def mapRingOfFiniteProducts (F : C ⥤ D) [Limits.PreservesFiniteProducts F] :
    RingObjCat C ⥤ RingObjCat D :=
  @mapRing C _ _ _ D _ _ _ F (Braided.ofChosenFiniteProducts F)

/-- Forgetting internal rings after the canonical finite-product lift recovers the original
functor on underlying objects. -/
noncomputable def mapRingOfFiniteProductsForgetIso (F : C ⥤ D)
    [Limits.PreservesFiniteProducts F] :
    mapRingOfFiniteProducts F ⋙ RingObjCat.forget D ≅ RingObjCat.forget C ⋙ F :=
  Iso.refl _

/-- Changing the proof-irrelevant braided structure on a fixed functor does not change its
lift to internal rings, up to the canonical identity-on-carriers isomorphism. -/
noncomputable def mapRingBraidedIso (F : C ⥤ D) (b₁ b₂ : F.Braided) :
    @mapRing C _ _ _ D _ _ _ F b₁ ≅ @mapRing C _ _ _ D _ _ _ F b₂ :=
  @mapRingNatIso C _ _ _ D _ _ _ F F b₁ b₂ (Iso.refl F)

/-- A natural transformation between finite-product-preserving functors lifts canonically to
their actions on internal rings. -/
noncomputable def mapRingOfFiniteProductsNatTrans {F G : C ⥤ D}
    [Limits.PreservesFiniteProducts F] [Limits.PreservesFiniteProducts G] (α : F ⟶ G) :
    mapRingOfFiniteProducts F ⟶ mapRingOfFiniteProducts G :=
  @mapRingNatTrans C _ _ _ D _ _ _ F G
    (Braided.ofChosenFiniteProducts F) (Braided.ofChosenFiniteProducts G) α

/-- A natural isomorphism between finite-product-preserving functors lifts canonically to
their actions on internal rings. -/
noncomputable def mapRingOfFiniteProductsNatIso {F G : C ⥤ D}
    [Limits.PreservesFiniteProducts F] [Limits.PreservesFiniteProducts G] (e : F ≅ G) :
    mapRingOfFiniteProducts F ≅ mapRingOfFiniteProducts G :=
  @mapRingNatIso C _ _ _ D _ _ _ F G
    (Braided.ofChosenFiniteProducts F) (Braided.ofChosenFiniteProducts G) e

/-- An adjunction between finite-product-preserving functors induces an adjunction on their
canonical actions on internal rings. -/
noncomputable def mapRingOfFiniteProductsAdjunction {F : C ⥤ D}
    [Limits.PreservesFiniteProducts F] {G : D ⥤ C}
    [Limits.PreservesFiniteProducts G] (adj : F ⊣ G) :
    mapRingOfFiniteProducts F ⊣ mapRingOfFiniteProducts G :=
  @mapRingAdjunction C _ _ _ D _ _ _ F
    (Braided.ofChosenFiniteProducts F) G (Braided.ofChosenFiniteProducts G) adj

/-- The canonical braided structure on a composite, named so that comparison APIs can pass
the structures of the two factors explicitly without installing local instances. -/
noncomputable abbrev compositeBraided {E : Type uE} [Category.{vE} E]
    [CartesianMonoidalCategory E] [BraidedCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided] : (F ⋙ G).Braided :=
  inferInstance

/-- Mapping internal rings along the identity by the canonical finite-product lift is
naturally isomorphic to the identity functor. -/
noncomputable def mapRingOfFiniteProductsIdIso :
    mapRingOfFiniteProducts (𝟭 C) ≅ 𝟭 (RingObjCat C) :=
  mapRingBraidedIso (𝟭 C) (Braided.ofChosenFiniteProducts (𝟭 C)) inferInstance ≪≫
    mapRingIdIso

/-- The canonical finite-product lift along a composite agrees with successive lifts on
internal rings. -/
noncomputable def mapRingOfFiniteProductsCompIso {E : Type uE} [Category.{vE} E]
    [CartesianMonoidalCategory E] [BraidedCategory E]
    (F : C ⥤ D) [Limits.PreservesFiniteProducts F]
    (G : D ⥤ E) [Limits.PreservesFiniteProducts G] :
    mapRingOfFiniteProducts (F ⋙ G) ≅
      mapRingOfFiniteProducts F ⋙ mapRingOfFiniteProducts G :=
  mapRingBraidedIso (F ⋙ G) (Braided.ofChosenFiniteProducts (F ⋙ G))
      (@compositeBraided C _ _ _ D _ _ _ E _ _ _ F
        (Braided.ofChosenFiniteProducts F) G (Braided.ofChosenFiniteProducts G)) ≪≫
    @mapRingCompIso C _ _ _ D _ _ _ E _ _ _ F
      (Braided.ofChosenFiniteProducts F) G (Braided.ofChosenFiniteProducts G)

end CategoryTheory.Functor
