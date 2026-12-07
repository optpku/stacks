module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ThickeningExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme.Thickening.Gluing

/-!
# A scheme-valued inverse to small étale reduction

For a general thickening, realize the fixed relative-section extension by gluing
its canonical thickening of the given source scheme. No scheme representative
is selected from essential surjectivity. Inverses of specified comparison maps
are taken only after the named invertibility obligations below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace AlgebraicGeometry.AlgebraicSpace.ThickeningSmallInverse

open IsScheme.ThickeningGluing

private theorem ofOverMap_comp {S : Scheme.{u}} {A B C : Over S}
    (a : A ⟶ B) (b : B ⟶ C) : ofOverMap (a ≫ b) = ofOverMap a ≫ ofOverMap b :=
  (ofOverFunctor S).map_comp a b

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}
variable (i : X ⟶ Y) [IsThickening i]

/-- The extension is exactly the existing fixed relative-section object. -/
abbrev extension (U : smallEtaleSite X) : spacesEtaleSite Y :=
  etaleExtendObj U.hom i

/-- The immersion has the same target as `extension`. -/
abbrev immersion (U : smallEtaleSite X) : ofOver U.left ⟶ (extension i U).left :=
  etaleExtendImmersion U.hom i

instance immersion_isThickening (U : smallEtaleSite X) :
    IsThickening (immersion i U) :=
  ThickeningConstruction.immersion_isThickening i ((smallEtaleToSpaces X).obj U)

/-- The actual glued scheme, retaining the original base scheme. -/
def scheme (U : smallEtaleSite X) : Over S := gluedOver U.left (immersion i U)

/-- The specified gluing comparison, rather than an arbitrary representation. -/
def realization (U : smallEtaleSite X) : ofOver (scheme i U) ≅ (extension i U).left :=
  realizationIso U.left (immersion i U)

/-- Structure map of the glued scheme. -/
def hom (U : smallEtaleSite X) : ofOver (scheme i U) ⟶ Y :=
  (realization i U).hom ≫ (extension i U).hom

instance hom_etale (U : smallEtaleSite X) : Etale (hom i U) := by
  dsimp only [hom]
  infer_instance

/-- The inverse on objects is an actual scheme chart. -/
def obj (U : smallEtaleSite X) : smallEtaleSite Y :=
  smallEtaleSite.mk (hom i U) inferInstance

/-- Conjugate the map of fixed relative sections, then use Yoneda full faithfulness. -/
def mapLeft {U V : smallEtaleSite X} (f : U ⟶ V) : scheme i U ⟶ scheme i V :=
  ofOverPreimage ((realization i U).hom ≫
    ((spacesEtaleThickeningLift i).map ((smallEtaleToSpaces X).map f)).left ≫
      (realization i V).inv)

@[simp]
theorem mapLeft_realization {U V : smallEtaleSite X} (f : U ⟶ V) :
    ofOverMap (mapLeft i f) = (realization i U).hom ≫
      ((spacesEtaleThickeningLift i).map ((smallEtaleToSpaces X).map f)).left ≫
        (realization i V).inv := ofOverMap_preimage _

theorem mapLeft_over {U V : smallEtaleSite X} (f : U ⟶ V) :
    ofOverMap (mapLeft i f) ≫ hom i V = hom i U := by
  rw [mapLeft_realization, hom, hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((realization i U).hom ≫ ·)
    ((spacesEtaleThickeningLift i).map ((smallEtaleToSpaces X).map f)).w

/-- The realized arrow acts on the specified original closed fibre. -/
@[reassoc]
theorem immersion_map {U V : smallEtaleSite X} (f : U ⟶ V) :
    immersion i U ≫
        ((spacesEtaleThickeningLift i).map ((smallEtaleToSpaces X).map f)).left =
      ofOverMap f.left ≫ immersion i V :=
  ThickeningConstruction.immersion_naturality i ((smallEtaleToSpaces X).map f)

/-- Arrow of the inverse small site functor. -/
def map {U V : smallEtaleSite X} (f : U ⟶ V) : obj i U ⟶ obj i V :=
  MorphismProperty.CostructuredArrow.homMk (mapLeft i f) trivial (mapLeft_over i f)

theorem map_id (U : smallEtaleSite X) : map i (𝟙 U) = 𝟙 (obj i U) := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change ofOverMap (mapLeft i (𝟙 U)) = ofOverMap (𝟙 (scheme i U))
  rw [mapLeft_realization, (smallEtaleToSpaces X).map_id,
    (spacesEtaleThickeningLift i).map_id]
  change (realization i U).hom ≫ 𝟙 _ ≫ (realization i U).inv = 𝟙 _
  simp

theorem map_comp {U V W : smallEtaleSite X} (f : U ⟶ V) (g : V ⟶ W) :
    map i (f ≫ g) = map i f ≫ map i g := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change ofOverMap (mapLeft i (f ≫ g)) =
    ofOverMap (mapLeft i f ≫ mapLeft i g)
  rw [ofOverMap_comp, mapLeft_realization, mapLeft_realization,
    mapLeft_realization, (smallEtaleToSpaces X).map_comp,
    (spacesEtaleThickeningLift i).map_comp]
  simp only [MorphismProperty.Comma.comp_left, Category.assoc, Iso.inv_hom_id_assoc]

/-- The full scheme-valued inverse functor. -/
def lift : smallEtaleSite X ⥤ smallEtaleSite Y where
  obj := obj i
  map := map i
  map_id := map_id i
  map_comp := map_comp i

/-- Isomorphisms of represented charts are reflected through the chart inclusion. -/
private theorem chart_isIso {Z : AlgebraicSpace S} {U V : smallEtaleSite Z}
    (f : U ⟶ V) (h : IsIso (ofOverMap f.left)) : IsIso f := by
  let F := smallEtaleToSpaces Z ⋙
    MorphismProperty.Over.forget (@Etale S) ⊤ Z ⋙ CategoryTheory.Over.forget Z
  letI : IsIso (F.map f) := h
  exact isIso_of_reflects_iso f F

variable (hf : yoneda.relativelyRepresentable i)

omit [IsThickening i] in
/-- Base change of a chart arrow commutes with its scheme projection. -/
@[reassoc]
theorem reduction_map_snd {V W : smallEtaleSite Y} (f : V ⟶ W) :
    ofOverMap ((smallEtalePullback i hf).map f).left ≫ ofOverMap (hf.snd W.hom) =
      ofOverMap (hf.snd V.hom) ≫ ofOverMap f.left := by
  change yoneda.map (smallEtalePullback_mapLeft hf f) ≫ yoneda.map (hf.snd W.hom) =
    yoneda.map (hf.snd V.hom) ≫ yoneda.map f.left
  rw [smallEtalePullback_mapLeft, Functor.map_preimage]
  exact ((hf.isPullback W.hom).lift_snd _ _ _).trans (yoneda.map_comp _ _)

/-- The represented reduction square, as a square of algebraic spaces. -/
theorem reduction_square (V : smallEtaleSite Y) :
    IsPullback (ofOverMap (hf.snd V.hom)) ((smallEtalePullback i hf).obj V).hom V.hom i :=
  (isPullback_of_functorOfPoints (hf.isPullback V.hom)).flip

instance reduction_etale (V : smallEtaleSite Y) :
    Etale (((smallEtalePullback i hf).obj V).hom) :=
  ((smallEtalePullback i hf).obj V).prop

/-- Unit on underlying schemes: the canonical extension comparison followed by
inverse gluing realization. -/
def unitLeft (V : smallEtaleSite Y) :
    V.left ⟶ scheme i ((smallEtalePullback i hf).obj V) :=
  ofOverPreimage (etaleExtendCompare ((smallEtalePullback i hf).obj V).hom i
    (ofOverMap (hf.snd V.hom)) V.hom (reduction_square i hf V) ≫
      (realization i ((smallEtalePullback i hf).obj V)).inv)

theorem unitLeft_over (V : smallEtaleSite Y) :
    ofOverMap (unitLeft i hf V) ≫ hom i ((smallEtalePullback i hf).obj V) = V.hom := by
  rw [unitLeft, ofOverMap_preimage, hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact etaleExtendCompare_comp _ _ _ _ (reduction_square i hf V)

def unitHom (V : smallEtaleSite Y) : V ⟶ (smallEtalePullback i hf ⋙ lift i).obj V :=
  MorphismProperty.CostructuredArrow.homMk (unitLeft i hf V) trivial (unitLeft_over i hf V)

/-- Base-change calculation: the unit identifies the canonical closed immersions. -/
theorem unit_immersion (V : smallEtaleSite Y) :
    ofOverMap (hf.snd V.hom) ≫ ofOverMap (unitLeft i hf V) =
      immersion i ((smallEtalePullback i hf).obj V) ≫
        (realization i ((smallEtalePullback i hf).obj V)).inv := by
  rw [unitLeft, ofOverMap_preimage, ← Category.assoc,
    etaleExtendCompare_immersion]

/-- D1: invertibility concerns this specified canonical comparison only. -/
theorem unitHom_isIso (V : smallEtaleSite Y) : IsIso (unitHom i hf V) := by
  apply chart_isIso
  change IsIso (ofOverMap (unitLeft i hf V))
  rw [unitLeft, ofOverMap_preimage]
  let U := (smallEtaleToSpaces X).obj ((smallEtalePullback i hf).obj V)
  let e := (reduction_square i hf V).isoPullback
  have hc : e.inv ≫ U.hom = pullback.snd V.hom i :=
    (reduction_square i hf V).isoPullback_inv_snd
  letI := ThickeningConstruction.comparison_isIso i U V.hom e.inv hc
  let d := asIso (ThickeningConstruction.comparison i U V.hom e.inv hc)
  let d' : ofOver V.left ≅ (extension i ((smallEtalePullback i hf).obj V)).left :=
    { hom := d.hom
      inv := d.inv
      hom_inv_id := d.hom_inv_id
      inv_hom_id := d.inv_hom_id }
  change IsIso (d'.hom ≫ (realization i ((smallEtalePullback i hf).obj V)).inv)
  infer_instance

def unitComponent (V : smallEtaleSite Y) : V ≅ (smallEtalePullback i hf ⋙ lift i).obj V := by
  letI := unitHom_isIso i hf V
  exact asIso (unitHom i hf V)

theorem unit_naturality {V W : smallEtaleSite Y} (f : V ⟶ W) :
    f ≫ (unitComponent i hf W).hom =
      (unitComponent i hf V).hom ≫ (smallEtalePullback i hf ⋙ lift i).map f := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change ofOverMap (f.left ≫ unitLeft i hf W) =
    ofOverMap (unitLeft i hf V ≫ mapLeft i ((smallEtalePullback i hf).map f))
  rw [ofOverMap_comp, ofOverMap_comp]
  letI : Surjective (ofOverMap (hf.snd V.hom)) :=
    Surjective.of_isPullback (reduction_square i hf V).flip inferInstance
  apply EtalePullbackDescent.hom_ext_of_surjective
    (hom i ((smallEtalePullback i hf).obj W)) (ofOverMap (hf.snd V.hom))
  · simp only [Category.assoc, unitLeft_over, mapLeft_over]
    exact f.w
  · calc
      ofOverMap (hf.snd V.hom) ≫ (ofOverMap f.left ≫ ofOverMap (unitLeft i hf W)) =
          (ofOverMap ((smallEtalePullback i hf).map f).left ≫
            immersion i ((smallEtalePullback i hf).obj W)) ≫
              (realization i ((smallEtalePullback i hf).obj W)).inv := by
        rw [← Category.assoc, ← reduction_map_snd i hf f, Category.assoc,
          unit_immersion, ← Category.assoc]
      _ = (immersion i ((smallEtalePullback i hf).obj V) ≫
          ((spacesEtaleThickeningLift i).map
            ((smallEtaleToSpaces X).map ((smallEtalePullback i hf).map f))).left) ≫
              (realization i ((smallEtalePullback i hf).obj W)).inv := by
        exact congrArg
          (· ≫ (realization i ((smallEtalePullback i hf).obj W)).inv)
          (immersion_map i ((smallEtalePullback i hf).map f)).symm
      _ = ofOverMap (hf.snd V.hom) ≫ (ofOverMap (unitLeft i hf V) ≫
          ofOverMap (mapLeft i ((smallEtalePullback i hf).map f))) := by
        rw [← Category.assoc (ofOverMap (hf.snd V.hom)), unit_immersion,
          mapLeft_realization]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

def unitIso : 𝟭 (smallEtaleSite Y) ≅ smallEtalePullback i hf ⋙ lift i :=
  NatIso.ofComponents (unitComponent i hf) (unit_naturality i hf)

/-- The realized extension has the same reduction square as its space extension. -/
theorem counit_condition (U : smallEtaleSite X) :
    (ofOverMap (hf.snd (hom i U)) ≫ (realization i U).hom) ≫
        (extension i U).hom = ((smallEtalePullback i hf).obj (obj i U)).hom ≫ i := by
  change (ofOverMap (hf.snd (hom i U)) ≫ (realization i U).hom) ≫
    (extension i U).hom = ((smallEtalePullback i hf).obj (obj i U)).hom ≫ i
  rw [Category.assoc]
  exact (hf.isPullback (hom i U)).w.symm

/-- Counit map of spaces: base change of realization followed by the explicit
closed-fibre evaluation map of the fixed relative-section extension. -/
def counitSpace (U : smallEtaleSite X) :
    ofOver ((smallEtalePullback i hf).obj (obj i U)).left ⟶ ofOver U.left :=
  pullback.lift (ofOverMap (hf.snd (hom i U)) ≫ (realization i U).hom)
    (((smallEtalePullback i hf).obj (obj i U)).hom) (counit_condition i hf U) ≫
      (ThickeningConstruction.closedFiberIso i ((smallEtaleToSpaces X).obj U)).inv

theorem counitSpace_over (U : smallEtaleSite X) :
    counitSpace i hf U ≫ U.hom = ((smallEtalePullback i hf).obj (obj i U)).hom := by
  have h :
      (ThickeningConstruction.closedFiberIso i ((smallEtaleToSpaces X).obj U)).inv ≫
        U.hom = pullback.snd (extension i U).hom i := by
    apply (cancel_epi
      (ThickeningConstruction.closedFiberIso i ((smallEtaleToSpaces X).obj U)).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact (pullback.lift_snd _ _ _).symm
  dsimp only [counitSpace]
  rw [Category.assoc, h, pullback.lift_snd]

def counitHom (U : smallEtaleSite X) :
    (lift i ⋙ smallEtalePullback i hf).obj U ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (ofOverPreimage (counitSpace i hf U)) trivial
    (by
      change ofOverMap (ofOverPreimage (counitSpace i hf U)) ≫ U.hom = ((smallEtalePullback i hf).obj (obj i U)).hom
      rw [ofOverMap_preimage]
      exact counitSpace_over i hf U)

/-- The counit identifies the two canonical closed-fibre immersions. -/
@[reassoc]
theorem counit_immersion (U : smallEtaleSite X) :
    ofOverMap (counitHom i hf U).left ≫ immersion i U =
      ofOverMap (hf.snd (hom i U)) ≫ (realization i U).hom := by
  change ofOverMap (ofOverPreimage (counitSpace i hf U)) ≫ immersion i U = _
  rw [ofOverMap_preimage]
  dsimp only [counitSpace]
  change (_ ≫ (ThickeningConstruction.closedFiberIso i
    ((smallEtaleToSpaces X).obj U)).inv) ≫
      ThickeningConstruction.immersion i ((smallEtaleToSpaces X).obj U) = _
  rw [Category.assoc, ThickeningConstruction.closedFiberIso_inv_immersion]
  exact pullback.lift_fst _ _ _

/-- D1: invertibility of the specified closed-fibre evaluation comparison. -/
theorem counitHom_isIso (U : smallEtaleSite X) : IsIso (counitHom i hf U) := by
  apply chart_isIso
  change IsIso (ofOverMap (ofOverPreimage (counitSpace i hf U)))
  rw [ofOverMap_preimage]
  let m := pullback.map (hom i U) i (extension i U).hom i
    (realization i U).hom (𝟙 X) (𝟙 Y)
    (by simp only [Category.comp_id]; rfl) (by simp)
  have mfst : m ≫ pullback.fst (extension i U).hom i =
      pullback.fst (hom i U) i ≫ (realization i U).hom := pullback.lift_fst _ _ _
  have msnd : m ≫ pullback.snd (extension i U).hom i =
      pullback.snd (hom i U) i ≫ 𝟙 X := pullback.lift_snd _ _ _
  have hfst : (smallEtalePullback_objIso hf (obj i U)).hom ≫
      pullback.fst (hom i U) i = ofOverMap (hf.snd (hom i U)) :=
    pullback.lift_fst _ _ _
  have hsnd : (smallEtalePullback_objIso hf (obj i U)).hom ≫
      pullback.snd (hom i U) i = ((smallEtalePullback i hf).obj (obj i U)).hom :=
    pullback.lift_snd _ _ _
  have h : counitSpace i hf U =
      (smallEtalePullback_objIso hf (obj i U)).hom ≫ m ≫
        (ThickeningConstruction.closedFiberIso i ((smallEtaleToSpaces X).obj U)).inv := by
    dsimp only [counitSpace]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, mfst, ← Category.assoc, hfst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, msnd, ← Category.assoc, hsnd, Category.comp_id]
      exact pullback.lift_snd _ _ _
  rw [h]
  infer_instance

def counitComponent (U : smallEtaleSite X) :
    (lift i ⋙ smallEtalePullback i hf).obj U ≅ U := by
  letI := counitHom_isIso i hf U
  exact asIso (counitHom i hf U)

theorem counit_naturality {U V : smallEtaleSite X} (f : U ⟶ V) :
    (lift i ⋙ smallEtalePullback i hf).map f ≫ (counitComponent i hf V).hom =
      (counitComponent i hf U).hom ≫ f := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change ofOverMap (((smallEtalePullback i hf).map (map i f)).left ≫
      (counitHom i hf V).left) = ofOverMap ((counitHom i hf U).left ≫ f.left)
  rw [ofOverMap_comp, ofOverMap_comp]
  apply (cancel_mono (immersion i V)).mp
  rw [Category.assoc, counit_immersion, ← Category.assoc,
    reduction_map_snd i hf (map i f), Category.assoc]
  change ofOverMap (hf.snd (hom i U)) ≫ (ofOverMap (mapLeft i f) ≫
      (realization i V).hom) = _
  rw [mapLeft_realization]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← immersion_map i f]
  rw [← Category.assoc, ← counit_immersion]
  simp only [Category.assoc]

def counitIso : lift i ⋙ smallEtalePullback i hf ≅ 𝟭 (smallEtaleSite X) :=
  NatIso.ofComponents (counitComponent i hf) (counit_naturality i hf)

theorem triangle (V : smallEtaleSite Y) :
    (smallEtalePullback i hf).map ((unitIso i hf).hom.app V) ≫
      (counitIso i hf).hom.app ((smallEtalePullback i hf).obj V) = 𝟙 _ := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change ofOverMap (((smallEtalePullback i hf).map (unitHom i hf V)).left ≫
      (counitHom i hf ((smallEtalePullback i hf).obj V)).left) =
    ofOverMap (𝟙 ((smallEtalePullback i hf).obj V).left)
  rw [ofOverMap_comp]
  change _ = 𝟙 _
  apply (cancel_mono (immersion i ((smallEtalePullback i hf).obj V))).mp
  rw [Category.assoc, counit_immersion, ← Category.assoc,
    reduction_map_snd i hf (unitHom i hf V), Category.assoc]
  change ofOverMap (hf.snd V.hom) ≫ (ofOverMap (unitLeft i hf V) ≫ _) = _
  rw [← Category.assoc, unit_immersion]
  simp

/-- The forward functor is definitionally the original small étale pullback. -/
def equivalence : smallEtaleSite Y ≌ smallEtaleSite X where
  functor := smallEtalePullback i hf
  inverse := lift i
  unitIso := unitIso i hf
  counitIso := counitIso i hf
  functor_unitIso_comp := triangle i hf

@[simp]
theorem equivalence_functor : (equivalence i hf).functor = smallEtalePullback i hf := rfl

/-- Both directions and inverse laws are available without unfolding the construction. -/
theorem unit_inverse_laws (V : smallEtaleSite Y) :
    (unitComponent i hf V).hom ≫ (unitComponent i hf V).inv = 𝟙 _ ∧
      (unitComponent i hf V).inv ≫ (unitComponent i hf V).hom = 𝟙 _ :=
  ⟨(unitComponent i hf V).hom_inv_id, (unitComponent i hf V).inv_hom_id⟩

theorem counit_inverse_laws (U : smallEtaleSite X) :
    (counitComponent i hf U).hom ≫ (counitComponent i hf U).inv = 𝟙 _ ∧
      (counitComponent i hf U).inv ≫ (counitComponent i hf U).hom = 𝟙 _ :=
  ⟨(counitComponent i hf U).hom_inv_id, (counitComponent i hf U).inv_hom_id⟩

/-- Base change of the realized chart, followed by counit, has the original projection. -/
theorem counit_baseChange (U : smallEtaleSite X) :
    ofOverMap (counitHom i hf U).left ≫ U.hom = ((smallEtalePullback i hf).obj (obj i U)).hom := by
  change ofOverMap (ofOverPreimage (counitSpace i hf U)) ≫ _ = _
  rw [ofOverMap_preimage]
  exact counitSpace_over i hf U

end AlgebraicGeometry.AlgebraicSpace.ThickeningSmallInverse
