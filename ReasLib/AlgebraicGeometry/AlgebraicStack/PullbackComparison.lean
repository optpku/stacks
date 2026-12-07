module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.Postcompose
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.FiniteType
import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations
import ReasLib.CategoryTheory.Fibered.PseudoPullback.Lift
import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory

/-!
# Comparison of two-fibre products of algebraic stacks

Postcomposing two morphisms of algebraic stacks induces a representable,
locally finite type comparison between their two-fibre products. Properties of
the relative diagonal control the separation and finiteness of this comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace PullbackComparison

open scoped BasedFunctor

open BasedCategory

universe uC vC uA vA uX vX uY vY uZ vZ

variable {C : Type uC} [Category.{vC} C]
variable {A : BasedCategory.{vA, uA} C}
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}
variable {f : X ⥤ᵇ Z} {g : Y ⥤ᵇ Z}

/-- Assemble an object isomorphism from its two vertical projection isomorphisms. -/
private noncomputable def componentIso {F G : A ⥤ᵇ PseudoPullback f g}
    (e : F ⋙ PseudoPullback.fst f g ≅ G ⋙ PseudoPullback.fst f g)
    (d : F ⋙ PseudoPullback.snd f g ≅ G ⋙ PseudoPullback.snd f g)
    (w : ∀ a, CommSq (f.map (e.hom.toNatTrans.app a))
      (PseudoPullback.comparison (F.obj a))
      (PseudoPullback.comparison (G.obj a)) (g.map (d.hom.toNatTrans.app a)))
    (a : A.obj) : F.obj a ≅ G.obj a :=
  PseudoPullback.mkIso
    (eqToIso ((F.w_obj a).trans (G.w_obj a).symm))
    ((BasedNatIso.toNatIso e).app a) ((BasedNatIso.toNatIso d).app a)
    (by
      change X.p.IsHomLift
        (eqToHom ((F.w_obj a).trans (G.w_obj a).symm)) (e.hom.toNatTrans.app a)
      haveI := e.hom.isHomLift' a
      have h : X.p.IsHomLift
          (eqToHom (F.w_obj a) ≫ 𝟙 (A.p.obj a) ≫ eqToHom (G.w_obj a).symm)
          (e.hom.toNatTrans.app a) := inferInstance
      simpa only [Category.id_comp, Category.comp_id, eqToHom_trans] using h)
    (by
      change Y.p.IsHomLift
        (eqToHom ((F.w_obj a).trans (G.w_obj a).symm)) (d.hom.toNatTrans.app a)
      haveI := d.hom.isHomLift' a
      have h : Y.p.IsHomLift
          (eqToHom (F.w_obj a) ≫ 𝟙 (A.p.obj a) ≫ eqToHom (G.w_obj a).symm)
          (d.hom.toNatTrans.app a) := inferInstance
      simpa only [Category.id_comp, Category.comp_id, eqToHom_trans] using h)
    (w a)

/-- Compatible natural isomorphisms on both projections assemble over the base. -/
private noncomputable def componentNatIso {F G : A ⥤ᵇ PseudoPullback f g}
    (e : F ⋙ PseudoPullback.fst f g ≅ G ⋙ PseudoPullback.fst f g)
    (d : F ⋙ PseudoPullback.snd f g ≅ G ⋙ PseudoPullback.snd f g)
    (w : ∀ a, CommSq (f.map (e.hom.toNatTrans.app a))
      (PseudoPullback.comparison (F.obj a))
      (PseudoPullback.comparison (G.obj a)) (g.map (d.hom.toNatTrans.app a))) : F ≅ G :=
  BasedNatIso.ofComponents (componentIso e d w)
    (by
      intro a b φ
      apply PseudoPullback.hom_ext
      · exact e.hom.toNatTrans.naturality φ
      · exact d.hom.toNatTrans.naturality φ)
    (by
      intro a
      apply IsHomLift.of_fac (PseudoPullback f g).p
        (𝟙 (A.p.obj a)) (componentIso e d w a).hom (F.w_obj a) (G.w_obj a)
      change 𝟙 (A.p.obj a) =
        eqToHom (F.w_obj a).symm ≫
          eqToHom ((F.w_obj a).trans (G.w_obj a).symm) ≫ eqToHom (G.w_obj a)
      simp)

end PullbackComparison

namespace PullbackComparison

open scoped BasedFunctor

open AlgebraicGeometry FiberedCategoryOver.Groupoids BasedCategory
open Bicategory
variable {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
variable (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
variable {U : Over S}
variable (y : GroupoidsOver.slice U ⟶
  TwoFibreProduct.apex.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h))

/-- The given comparison, viewed as a based functor. -/
private noncomputable abbrev i := TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h
/-- The canonical map to the self product of the postcomposing morphism. -/
private noncomputable abbrev m := TwoFibreProduct.map.{u + 1, u, u + 1, u}
  (CospanTransform.mk f g (𝟙 T) (ρ_ (f ≫ h)).symm (ρ_ (g ≫ h)).symm)
private noncomputable abbrev L := PseudoPullback y.hom (i f g h).hom
private noncomputable abbrev R := PseudoPullback (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom

/-- Postcomposition applies the functor to the stored comparison arrow. -/
private theorem comparison_i (a : (TwoFibreProduct.apex.{u + 1, u, u + 1, u} f g).1.obj) :
    PseudoPullback.comparison ((i f g h).hom.obj a) =
      h.hom.map (PseudoPullback.comparison a) := by
  rcases X with ⟨X, hX⟩
  rcases Y with ⟨Y, hY⟩
  rcases Z with ⟨Z, hZ⟩
  rcases T with ⟨T, hT⟩
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  rcases h with ⟨h⟩
  simp only [InducedBicategory.categoryStruct_comp_hom, comp_def, i, TwoFibreProduct.mapPostcompose,
    TwoFibreProduct.map, TwoFibreProduct.postcomposeCospan, TwoFibreProduct.CospanTransform.forget,
    BasedCospanTransform.Bicategorical.obj, BasedCospanTransform.mk, ObjectProperty.FullSubbicategory.ι,
    InducedBicategory.forget, StrictPseudofunctor.mk', InducedBicategory.bicategory_Hom,
    InducedBicategory.categoryStruct_id_hom, BasedCategory.id_def, eqToIso_refl, CospanTransform.map, Iso.refl_symm,
    PseudoPullback.map.obj.comparison, BasedCospanTransform.left, BasedFunctor.fiberFunctor.comp,
    BasedFunctor.fiberFunctor, Functor.Fiber.inducedFunctor, Functor.comp_map, BasedCospanTransform.right,
    BasedCospanTransform.base, BasedNatIso.fiber, BasedCospanTransform.leftIso, CospanTransform.mk_leftIso,
    Iso.trans_refl, Iso.refl_trans, BasedCospanTransform.rightIso, CospanTransform.mk_rightIso, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, InducedBicategory.bicategory_leftUnitor_hom_hom,
    BasedFunctor.id_comp, Iso.symm_hom, Functor.mapIso_inv, InducedBicategory.bicategory_leftUnitor_inv_hom]
  change 𝟙 _ ≫ h.map (PseudoPullback.comparison a) ≫ 𝟙 _ =
    h.map (PseudoPullback.comparison a)
  simp only [Category.id_comp, Category.comp_id]

/-- The canonical map to the self product retains the comparison arrow. -/
private theorem comparison_m
    (a : (TwoFibreProduct.apex.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).1.obj) :
    PseudoPullback.comparison ((m f g h).hom.obj a) =
      PseudoPullback.comparison a := by
  rcases X with ⟨X, hX⟩
  rcases Y with ⟨Y, hY⟩
  rcases Z with ⟨Z, hZ⟩
  rcases T with ⟨T, hT⟩
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  rcases h with ⟨h⟩
  simp only [m, TwoFibreProduct.map, InducedBicategory.categoryStruct_comp_hom, comp_def,
    InducedBicategory.bicategory_Hom, TwoFibreProduct.CospanTransform.forget, BasedCospanTransform.Bicategorical.obj,
    BasedCospanTransform.mk, BasedFunctor.comp_assoc, ObjectProperty.FullSubbicategory.ι, InducedBicategory.forget,
    StrictPseudofunctor.mk', InducedBicategory.categoryStruct_id_hom, BasedCategory.id_def, eqToIso_refl,
    CospanTransform.map, Iso.refl_symm, PseudoPullback.map.obj.comparison, BasedCospanTransform.left,
    BasedFunctor.fiberFunctor.comp, BasedFunctor.fiberFunctor, Functor.Fiber.inducedFunctor, Functor.comp_map,
    BasedCospanTransform.right, BasedCospanTransform.base, BasedNatIso.fiber, BasedCospanTransform.leftIso,
    CospanTransform.mk_leftIso, Iso.trans_refl, Iso.refl_trans, BasedCospanTransform.rightIso,
    CospanTransform.mk_rightIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    PrelaxFunctor.mapFunctor_map, InducedBicategory.bicategory_rightUnitor_inv_hom, BasedFunctor.comp_id,
    Functor.mapIso_inv, Iso.symm_inv, InducedBicategory.bicategory_rightUnitor_hom_hom]
  change 𝟙 _ ≫ PseudoPullback.comparison a ≫ 𝟙 _ = PseudoPullback.comparison a
  simp only [Category.id_comp, Category.comp_id]

private noncomputable def firstCell :
    PseudoPullback.fst y.hom (i f g h).hom ⋙ y.hom ⋙
        (TwoFibreProduct.fst.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom ≅
      PseudoPullback.snd y.hom (i f g h).hom ⋙
        (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g).hom :=
  BasedNatIso.whiskerRight (PseudoPullback.comparisonIso y.hom (i f g h).hom)
    (TwoFibreProduct.fst.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom

private noncomputable def secondCell :
    PseudoPullback.fst y.hom (i f g h).hom ⋙ y.hom ⋙
        (TwoFibreProduct.snd.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom ≅
      PseudoPullback.snd y.hom (i f g h).hom ⋙
        (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g).hom :=
  BasedNatIso.whiskerRight (PseudoPullback.comparisonIso y.hom (i f g h).hom)
    (TwoFibreProduct.snd.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom

private noncomputable abbrev toZ := PseudoPullback.snd y.hom (i f g h).hom ⋙
  (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g).hom ⋙ f.hom

/-- The outer comparison uses the projected test isomorphism and the inner inverse. -/
private noncomputable def forwardCell :
    PseudoPullback.fst y.hom (i f g h).hom ⋙ (y ≫ m f g h).hom ≅
      toZ f g h y ⋙ (Hom.diagonal.{u + 1, u, u + 1} h).hom :=
  componentNatIso
    (BasedNatIso.whiskerRight (firstCell f g h y) f.hom)
    (BasedNatIso.whiskerRight (secondCell f g h y) g.hom ≪≫
      BasedNatIso.whiskerLeft (PseudoPullback.snd y.hom (i f g h).hom)
        (PseudoPullback.comparisonIso f.hom g.hom).symm)
    (by
      intro P
      constructor
      have w := (PseudoPullback.comm (PseudoPullback.comparison P)).w
      rw [comparison_i f g h] at w
      let a := (BasedNatIso.toNatIso (firstCell f g h y)).app P
      let b := (BasedNatIso.toNatIso (secondCell f g h y)).app P
      let c := PseudoPullback.comparisonIsoApp (PseudoPullback.sndObj P)
      change h.hom.map (f.hom.map a.hom) ≫ 𝟙 _ =
        PseudoPullback.comparison ((m f g h).hom.obj (y.hom.obj (PseudoPullback.fstObj P))) ≫
          h.hom.map (g.hom.map b.hom ≫ c.inv)
      rw [comparison_m f g h]
      change h.hom.map (f.hom.map a.hom) ≫ h.hom.map c.hom =
        PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) ≫
          h.hom.map (g.hom.map b.hom) at w
      calc
        _ = h.hom.map (f.hom.map a.hom) := Category.comp_id _
        _ = (PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) ≫
            h.hom.map (g.hom.map b.hom)) ≫ h.hom.map c.inv :=
          (Iso.eq_comp_inv (h.hom.toFunctor.mapIso c)).2 w
        _ = _ := by
          rw [h.hom.toFunctor.map_comp, Category.assoc]
          rfl)

/-- The forward functor retains the test object and uses the first image in the common target. -/
private noncomputable def forward : L f g h y ⥤ᵇ R f g h y :=
  PseudoPullback.lift (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom
    (PseudoPullback.fst y.hom (i f g h).hom) (toZ f g h y)
    (forwardCell f g h y)

private noncomputable abbrev leftR :=
  PseudoPullback.fst (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom ⋙ y.hom ⋙
    (TwoFibreProduct.fst.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom
private noncomputable abbrev rightR :=
  PseudoPullback.fst (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom ⋙ y.hom ⋙
    (TwoFibreProduct.snd.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h)).hom

private noncomputable def leftRCell :
    leftR f g h y ⋙ f.hom ≅
      PseudoPullback.snd (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom :=
  BasedNatIso.whiskerRight
    (PseudoPullback.comparisonIso (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom)
    (TwoFibreProduct.fst.{u + 1, u, u + 1, u} h h).hom

private noncomputable def rightRCell :
    rightR f g h y ⋙ g.hom ≅
      PseudoPullback.snd (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom :=
  BasedNatIso.whiskerRight
    (PseudoPullback.comparisonIso (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom)
    (TwoFibreProduct.snd.{u + 1, u, u + 1, u} h h).hom

/-- Recover the inner isomorphism by composing the first outer isomorphism with the inverse second. -/
private noncomputable def backA : R f g h y ⥤ᵇ (TwoFibreProduct.apex.{u + 1, u, u + 1, u} f g).1 :=
  PseudoPullback.lift f.hom g.hom (leftR f g h y) (rightR f g h y)
    (leftRCell f g h y ≪≫ (rightRCell f g h y).symm)

/-- The recovered inner isomorphism maps to the original test comparison. -/
private noncomputable def backCell :
    PseudoPullback.fst (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom ⋙ y.hom ≅
      backA f g h y ⋙ (i f g h).hom :=
  componentNatIso (Iso.refl _) (Iso.refl _)
    (by
      intro P
      constructor
      have w := (PseudoPullback.comm (PseudoPullback.comparison P)).w
      let a := (BasedNatIso.toNatIso (leftRCell f g h y)).app P
      let b := (BasedNatIso.toNatIso (rightRCell f g h y)).app P
      change h.hom.map a.hom ≫ 𝟙 _ =
        PseudoPullback.comparison ((m f g h).hom.obj (y.hom.obj (PseudoPullback.fstObj P))) ≫
          h.hom.map b.hom at w
      rw [comparison_m f g h, Category.comp_id] at w
      change (f.hom ⋙ h.hom).map (𝟙 _) ≫
          PseudoPullback.comparison ((i f g h).hom.obj ((backA f g h y).obj P)) =
        PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) ≫
          (g.hom ⋙ h.hom).map (𝟙 _)
      have hb : h.hom.map (a.hom ≫ b.inv) =
          PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) := by
        rw [h.hom.toFunctor.map_comp]
        exact (Iso.comp_inv_eq (h.hom.toFunctor.mapIso b)).2 w
      change h.hom.map (PseudoPullback.comparison ((backA f g h y).obj P)) =
        PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) at hb
      have hh := (comparison_i f g h ((backA f g h y).obj P)).trans hb
      have hl := congrArg
        (fun t => t ≫ PseudoPullback.comparison ((i f g h).hom.obj ((backA f g h y).obj P)))
        ((f.hom ⋙ h.hom).toFunctor.map_id ((leftR f g h y).obj P))
      have hr := congrArg
        (fun t => PseudoPullback.comparison (y.hom.obj (PseudoPullback.fstObj P)) ≫ t)
        ((g.hom ⋙ h.hom).toFunctor.map_id ((rightR f g h y).obj P))
      exact hl.trans ((Category.id_comp _).trans
        (hh.trans ((Category.comp_id _).symm.trans hr.symm))))

/-- The inverse functor retains the test object and its two objects over the original cospan. -/
private noncomputable def backward : R f g h y ⥤ᵇ L f g h y :=
  PseudoPullback.lift y.hom (i f g h).hom
    (PseudoPullback.fst (y ≫ m f g h).hom (Hom.diagonal.{u + 1, u, u + 1} h).hom)
    (backA f g h y) (backCell f g h y)

/-- The original test comparison identifies the recovered inner object with the original one. -/
private noncomputable def unitSecond :
    PseudoPullback.snd y.hom (i f g h).hom ≅
      forward f g h y ⋙ backA f g h y :=
  componentNatIso (firstCell f g h y).symm (secondCell f g h y).symm
    (by
      intro P
      constructor
      let a := (BasedNatIso.toNatIso (firstCell f g h y)).app P
      let b := (BasedNatIso.toNatIso (secondCell f g h y)).app P
      let c := PseudoPullback.comparisonIsoApp (PseudoPullback.sndObj P)
      change f.hom.map a.inv ≫
          (f.hom.map a.hom ≫ (c.hom ≫ g.hom.map b.inv)) =
        c.hom ≫ g.hom.map b.inv
      simp only [← Category.assoc, ← f.hom.toFunctor.map_comp,
        a.inv_hom_id, f.hom.toFunctor.map_id, Category.id_comp]
      rfl)

/-- The unit is the identity on the projection to the test category. -/
private noncomputable def unit :
    (𝟭 (L f g h y)) ≅ forward f g h y ⋙ backward f g h y :=
  componentNatIso (Iso.refl _) (unitSecond f g h y)
    (by
      intro P
      constructor
      change y.hom.map (𝟙 _) ≫ _ = _
      rw [y.hom.toFunctor.map_id]
      apply PseudoPullback.hom_ext
      · let a := (BasedNatIso.toNatIso (firstCell f g h y)).app P
        change 𝟙 _ ≫ 𝟙 _ = a.hom ≫ a.inv
        simp
      · let b := (BasedNatIso.toNatIso (secondCell f g h y)).app P
        change 𝟙 _ ≫ 𝟙 _ = b.hom ≫ b.inv
        simp)

/-- The counit uses the first outer isomorphism and is the identity on the test projection. -/
private noncomputable def counit :
    backward f g h y ⋙ forward f g h y ≅ (𝟭 (R f g h y)) :=
  componentNatIso (Iso.refl _) (leftRCell f g h y)
    (by
      intro P
      constructor
      change (y ≫ m f g h).hom.map (𝟙 _) ≫ _ = _
      rw [(y ≫ m f g h).hom.toFunctor.map_id]
      apply PseudoPullback.hom_ext
      · let a := (BasedNatIso.toNatIso (leftRCell f g h y)).app P
        change 𝟙 _ ≫ a.hom = f.hom.map (𝟙 _) ≫ a.hom
        simp
      · let a := (BasedNatIso.toNatIso (leftRCell f g h y)).app P
        let b := (BasedNatIso.toNatIso (rightRCell f g h y)).app P
        change 𝟙 _ ≫ b.hom =
          (g.hom.map (𝟙 _) ≫ (b.hom ≫ a.inv)) ≫ a.hom
        simp)

/-- Explicit inverse data, with both natural isomorphisms over the base. -/
private noncomputable def quasiInverse : BasedFunctor.QuasiInverse (forward f g h y) where
  inverse := backward f g h y
  unitIso := unit f g h y
  counitIso := counit f g h y

end PullbackComparison

open PullbackComparison in
/-- The comparison is the base change of the relative diagonal: its scheme-slice
models, including their projection triangles, are exactly the models obtained
by composing the test map with the canonical map to `Z ×_T Z`.

Stacks, Tag 050H, proof (using Tag 04Z1). The explicit inverse data above
identify the two iterated iso-comma categories while retaining the first projection. -/
theorem representsBaseChange_mapPostcompose_iff {S : Scheme.{u}}
    {X Y Z T : GroupoidsOver S} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    {U : Over S}
    (y : GroupoidsOver.slice U ⟶
      TwoFibreProduct.apex.{u + 1, u, u + 1, u} (f ≫ h) (g ≫ h))
    (F : AlgebraicSpace S) (p : F ⟶ AlgebraicSpace.ofOver U) :
    RepresentsBaseChange (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h)
        y F p ↔
      RepresentsBaseChange (Hom.diagonal.{u + 1, u, u + 1} h)
        (y ≫ TwoFibreProduct.map
          (CospanTransform.mk f g (𝟙 T)
            (ρ_ (f ≫ h)).symm (ρ_ (g ≫ h)).symm)) F p := by
  let e : TwoFibreProduct.apex.{u + 1, u, u + 1, u} y (i f g h) ≌
      TwoFibreProduct.apex.{u + 1, u, u + 1, u} (y ≫ m f g h) (Hom.diagonal.{u + 1, u, u + 1} h) :=
    ObjectProperty.FullSubbicategory.equivalenceOfQuasiInverse
      (ofBasedFunctor (forward f g h y)) (quasiInverse f g h y)
  constructor
  · rintro ⟨a, ⟨t⟩⟩
    refine ⟨e.symm.trans a, ⟨?_⟩⟩
    exact whiskerLeftIso e.inv t
  · rintro ⟨a, ⟨t⟩⟩
    refine ⟨e.trans a, ⟨?_⟩⟩
    exact whiskerLeftIso e.hom t

/-- A property tested on scheme-slice models passes from the relative diagonal
to the comparison. The models have the same space and structure morphism, so
no stability or locality assumptions on the property are needed. -/
theorem has_mapPostcompose_of_diagonal {S : Scheme.{u}}
    {X Y Z T : GroupoidsOver S}
    {P : MorphismProperty (AlgebraicSpace S)}
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (hP : has P (Hom.diagonal.{u + 1, u, u + 1} h)) :
    has P (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) := by
  intro U y F p hp
  exact hP _ F p ((representsBaseChange_mapPostcompose_iff f g h y F p).mp hp)

end AlgebraicGeometry.Groupoids.Hom

namespace AlgebraicGeometry.Groupoids.Hom.LocallyOfFiniteType

/-- The comparison between two-fibre products induced by postcomposition of
morphisms of algebraic stacks is representable by algebraic spaces and locally
of finite type. -/
instance mapPostcompose {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) :
    LocallyOfFiniteType (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) := by
  constructor
  · intro U y
    obtain ⟨F, p, hp⟩ := (LocallyOfFiniteType.representable
      (f := Hom.diagonal.{u + 1, u, u + 1} h))
      (y ≫ TwoFibreProduct.map
        (CospanTransform.mk f g (𝟙 T)
          (ρ_ (f ≫ h)).symm (ρ_ (g ≫ h)).symm))
    exact ⟨F, p, (representsBaseChange_mapPostcompose_iff f g h y F p).mpr hp⟩
  · exact has_mapPostcompose_of_diagonal f g h
      (LocallyOfFiniteType.of_represents
        (f := Hom.diagonal.{u + 1, u, u + 1} h))

end AlgebraicGeometry.Groupoids.Hom.LocallyOfFiniteType

namespace AlgebraicGeometry.AlgebraicStack

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition is representable by algebraic spaces. -/
theorem relativelyRepresentable_mapPostcompose {S : Scheme.{u}}
    {X Y Z T : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    [AlgebraicStack Z] [AlgebraicStack T] (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : Z ⟶ T) :
    relativelyRepresentableByAlgebraicSpaces (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.LocallyOfFiniteType.relativelyRepresentable
    (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h)

/-- The comparison between two-fibre products of algebraic stacks is
quasi-separated if the relative diagonal of the postcomposing morphism is
quasi-separated. -/
theorem mapPostcompose_quasiSeparated {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (h_quasiSeparated :
      Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S)
        (Hom.diagonal.{u + 1, u, u + 1} h)) :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.has_mapPostcompose_of_diagonal f g h h_quasiSeparated

/-- The comparison between two-fibre products of algebraic stacks is
separated if the relative diagonal of the postcomposing morphism is separated. -/
theorem mapPostcompose_separated {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (h_separated :
      Groupoids.Hom.has (@AlgebraicSpace.Separated S)
        (Hom.diagonal.{u + 1, u, u + 1} h)) :
    Groupoids.Hom.has (@AlgebraicSpace.Separated S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.has_mapPostcompose_of_diagonal f g h h_separated

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a DM morphism is unramified. -/
theorem mapPostcompose_unramified {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) [DM h] :
    Groupoids.Hom.has (@AlgebraicSpace.Unramified S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.has_mapPostcompose_of_diagonal f g h (DM.spec h)

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a quasi-DM morphism is locally quasi-finite. -/
theorem mapPostcompose_locallyQuasiFinite {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) [QuasiDM h] :
    Groupoids.Hom.has (@AlgebraicSpace.LocallyQuasiFinite S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.has_mapPostcompose_of_diagonal f g h (QuasiDM.spec h)

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a separated morphism is proper. -/
theorem mapPostcompose_proper {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) [Separated h] :
    Groupoids.Hom.has (@AlgebraicSpace.Proper S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  Groupoids.Hom.has_mapPostcompose_of_diagonal f g h (Separated.spec h)

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a quasi-separated morphism is quasi-compact and
quasi-separated. -/
theorem mapPostcompose_quasiCompact_quasiSeparated {S : Scheme.{u}}
    {X Y Z T : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    [AlgebraicStack Z] [AlgebraicStack T] (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : Z ⟶ T) [QuasiSeparated h] :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiCompact S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) ∧
      Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  ⟨Groupoids.Hom.has_mapPostcompose_of_diagonal f g h (QuasiSeparated.spec h).1,
    mapPostcompose_quasiSeparated f g h (QuasiSeparated.spec h).2⟩

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a quasi-separated morphism is quasi-compact. -/
theorem mapPostcompose_quasiCompact {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) [QuasiSeparated h] :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiCompact S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  (mapPostcompose_quasiCompact_quasiSeparated f g h).1

/-- The comparison between two-fibre products of algebraic stacks induced by
postcomposition with a quasi-separated morphism is quasi-separated. -/
theorem mapPostcompose_isQuasiSeparated {S : Scheme.{u}} {X Y Z T : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z] [AlgebraicStack T]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T) [QuasiSeparated h] :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S) (TwoFibreProduct.mapPostcompose.{u + 1, u, u + 1, u} f g h) :=
  (mapPostcompose_quasiCompact_quasiSeparated f g h).2

end AlgebraicGeometry.AlgebraicStack
