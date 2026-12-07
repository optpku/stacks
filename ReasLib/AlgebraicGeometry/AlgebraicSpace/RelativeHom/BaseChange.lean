module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.SheafHom

/-!
# Base change of relative morphism sheaves

The relative-Hom sheaf is compatible with pullback of the base algebraic space.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {B B' : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false

/-- The chosen fibre product `Y' = B' ×_B Y`, viewed as an object over `B'`. -/
abbrev pullbackObj (Y : Over B) (h : B' ⟶ B) : Over B' :=
  Over.mk (pullback.fst h Y.hom)

/-- The structure morphism of `pullbackObj Y h` is the projection to `B'`. -/
theorem pullbackObj_hom (Y : Over B) (h : B' ⟶ B) :
    (pullbackObj Y h).hom = pullback.fst h Y.hom :=
  rfl

/-- The canonical isomorphism `T ×_{B'} Y' ≅ T ×_B Y` obtained by pasting
the fibre-product square defining `Y'`. -/
def fiberIso (Y : Over B) (h : B' ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    pullback a' (pullbackObj Y h).hom ≅ pullback (a' ≫ h) Y.hom :=
  pullbackRightPullbackFstIso h Y.hom a'

/-- `fiberIso` identifies the projections to the test scheme. -/
theorem fiberIso_fst (Y : Over B) (h : B' ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    (fiberIso Y h a').hom ≫ pullback.fst (a' ≫ h) Y.hom =
      pullback.fst a' (pullbackObj Y h).hom :=
  by exact pullbackRightPullbackFstIso_hom_fst h Y.hom a'

/-- `fiberIso` identifies the projections to `Y`. -/
theorem fiberIso_snd (Y : Over B) (h : B' ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    (fiberIso Y h a').hom ≫ pullback.snd (a' ≫ h) Y.hom =
      pullback.snd a' (pullbackObj Y h).hom ≫ pullback.snd h Y.hom :=
  by exact pullbackRightPullbackFstIso_hom_snd h Y.hom a'

private theorem pullback_eqToHom_fst {T : Over S} (Z : Over B)
    {a b : ofOver T ⟶ B} (e : a = b) :
    eqToHom (congrArg (fun t ↦ pullback t Z.hom) e) ≫ pullback.fst b Z.hom =
      pullback.fst a Z.hom := by
  subst b
  simp

/-- The forward map on relative-morphism pairs induced by base change. -/
def pairMap (Z X : Over B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (pullbackObj Z h).hom (pullbackObj X h).hom T) : Pair Z.hom X.hom T :=
  Pair.mk (p.a ≫ h)
    (BaseChangeMorphism.ofMap
      ((fiberIso Z h p.a).inv ≫ BaseChangeMorphism.toMap p.b ≫ pullback.snd h X.hom)
      (by
        erw [Category.assoc, Category.assoc, ← pullback.condition,
          ← Category.assoc (BaseChangeMorphism.toMap p.b),
          BaseChangeMorphism.toMap_comm]
        simp only [Category.assoc, fiberIso, pullbackObj]
        exact pullbackRightPullbackFstIso_inv_fst_assoc h Z.hom p.a (p.a ≫ h)))

/-- The inverse map on relative-morphism pairs induced by base change. -/
def pairInv (Z X : Over B) (h : B' ⟶ B) {T : Over S} (a' : ofOver T ⟶ B')
    (q : Pair Z.hom X.hom T) (hq : a' ≫ h = q.a) :
    Pair (pullbackObj Z h).hom (pullbackObj X h).hom T :=
  Pair.mk a'
    (BaseChangeMorphism.ofMap
      (pullback.lift (pullback.fst a' (pullbackObj Z h).hom ≫ a')
        ((fiberIso Z h a').hom ≫
          eqToHom (congrArg (fun t ↦ pullback t Z.hom) hq) ≫
            BaseChangeMorphism.toMap q.b)
        (by
          simp only [Category.assoc, BaseChangeMorphism.toMap_comm]
          rw [← Category.assoc (eqToHom (congrArg (fun t ↦ pullback t Z.hom) hq)),
            pullback_eqToHom_fst Z hq,
            ← Category.assoc (fiberIso Z h a').hom, fiberIso_fst, ← hq]))
      (by exact pullback.lift_fst _ _ _))

private theorem toMap_injective {B Z X : AlgebraicSpace S}
    {z : Z ⟶ B} {x : X ⟶ B} {T : Over S} {a : ofOver T ⟶ B}
    {b c : BaseChangeMorphism z x a}
    (e : BaseChangeMorphism.toMap b = BaseChangeMorphism.toMap c) : b = c := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (BaseChangeMorphism.over_fst b).trans
      (BaseChangeMorphism.over_fst c).symm
  · exact e

/-- The pointwise equivalence between relative morphisms after base change and
compatible pairs consisting of a base point and an original relative morphism. -/
def pairEquiv (Z X : Over B) (h : B' ⟶ B) (T : Over S) :
    Pair (pullbackObj Z h).hom (pullbackObj X h).hom T ≃
      { p : (ofOver T ⟶ B') × Pair Z.hom X.hom T // p.1 ≫ h = p.2.a } where
  toFun p := ⟨⟨p.a, pairMap Z X h p⟩, rfl⟩
  invFun p := pairInv Z X h p.1.1 p.1.2 p.2
  left_inv := by
    intro p
    rcases p with ⟨a, b⟩
    change pairInv Z X h a (pairMap Z X h (Pair.mk a b)) rfl = Pair.mk a b
    apply congrArg (Pair.mk a)
    apply toMap_injective
    dsimp only [pairInv, pairMap]
    simp only [BaseChangeMorphism.toMap_ofMap]
    apply pullback.hom_ext
    · erw [pullback.lift_fst, BaseChangeMorphism.toMap_comm]
    · rw [pullback.lift_snd]
      simp only [eqToHom_refl, Category.id_comp, Category.assoc,
        Iso.hom_inv_id_assoc]
  right_inv := by
    rintro ⟨⟨a, q⟩, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change pairMap Z X h (pairInv Z X h a q hq) = q
      rcases q with ⟨c, b⟩
      dsimp only at hq
      subst c
      apply congrArg (Pair.mk (a ≫ h))
      apply toMap_injective
      dsimp only [pairMap, pairInv]
      simp only [BaseChangeMorphism.toMap_ofMap]
      simp only [eqToHom_refl, Category.id_comp]
      erw [pullback.lift_snd]
      exact (fiberIso Z h a).inv_hom_id_assoc (BaseChangeMorphism.toMap b)

/-- `pairEquiv` sends a pair to its base point and transported relative morphism. -/
theorem pairEquiv_apply (Z X : Over B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (pullbackObj Z h).hom (pullbackObj X h).hom T) :
    (pairEquiv Z X h T p).1 = ⟨p.a, pairMap Z X h p⟩ :=
  by
    change (⟨⟨p.a, pairMap Z X h p⟩, rfl⟩ :
    { p : (ofOver T ⟶ B') × Pair Z.hom X.hom T // p.1 ≫ h = p.2.a }).1 = _
    rfl

/-- The inverse of `pairEquiv` is `pairInv` on compatible data. -/
theorem pairEquiv_symm_apply (Z X : Over B) (h : B' ⟶ B) {T : Over S}
    (p : (ofOver T ⟶ B') × Pair Z.hom X.hom T) (hp : p.1 ≫ h = p.2.a) :
    (pairEquiv Z X h T).symm ⟨p, hp⟩ = pairInv Z X h p.1 p.2 hp :=
  by
    change pairInv Z X h p.1 p.2 hp = _
    rfl

/-- The sheaf morphism induced by transporting relative-morphism pairs. -/
def toHomSheaf (Z X : Over B) (h : B' ⟶ B) :
    sheaf (pullbackObj Z h).hom (pullbackObj X h).hom ⟶ sheaf Z.hom X.hom :=
  Sheaf.homEquiv.symm
    { app T := TypeCat.ofHom (pairMap Z X h)
      naturality := sorry }

/-- The components of `toHomSheaf` are the pointwise transport maps. -/
theorem toHomSheaf_app (Z X : Over B) (h : B' ⟶ B) (T : (Over S)ᵒᵖ)
    (p : Pair (pullbackObj Z h).hom (pullbackObj X h).hom T.unop) :
    (toHomSheaf Z X h).hom.app T p = pairMap Z X h p :=
  by
    change pairMap Z X h p = _
    rfl

/-- The inverse sheaf morphism reconstructed objectwise from compatible pairs. -/
def pullbackIso_inv (Z X : Over B) (h : B' ⟶ B) :
    pullback (toSheaf.map h) (baseMap Z X) ⟶
      sheaf (pullbackObj Z h).hom (pullbackObj X h).hom :=
  Sheaf.homEquiv.symm
    { app T :=
        TypeCat.ofHom fun x ↦
          pairInv Z X h
            (yonedaEquiv.symm
              ((pullback.fst (toSheaf.map h) (baseMap Z X)).hom.app T x).down)
            ((pullback.snd (toSheaf.map h) (baseMap Z X)).hom.app T x)
            (by
              apply yonedaEquiv.injective
              erw [yonedaEquiv_comp, Equiv.apply_symm_apply]
              have hw := congrArg (fun f ↦ f.hom.app T x)
                (pullback.condition (f := toSheaf.map h) (g := baseMap Z X))
              change (toSheaf.map h).hom.app T
                  ((pullback.fst (toSheaf.map h) (baseMap Z X)).hom.app T x) =
                (baseMap Z X).hom.app T
                  ((pullback.snd (toSheaf.map h) (baseMap Z X)).hom.app T x) at hw
              rw [baseMap_app, toSheaf_map] at hw
              exact congrArg ULift.down hw)
      naturality := sorry }

/-- The canonical isomorphism between the base-changed relative-Hom sheaf and
the pullback of the original relative-Hom sheaf. -/
def pullbackIso (Z X : Over B) (h : B' ⟶ B) :
    sheaf (pullbackObj Z h).hom (pullbackObj X h).hom ≅
      pullback (toSheaf.map h) (baseMap Z X) where
  hom :=
    pullback.lift (baseMap (pullbackObj Z h) (pullbackObj X h))
      (toHomSheaf Z X h) (by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext T
        ext p
        change (toSheaf.map h).hom.app T
            ((baseMap (pullbackObj Z h) (pullbackObj X h)).hom.app T p) =
          (baseMap Z X).hom.app T ((toHomSheaf Z X h).hom.app T p)
        rw [baseMap_app, baseMap_app, toHomSheaf_app, toSheaf_map]
        apply ULift.ext
        exact (yonedaEquiv_comp p.a h).symm)
  inv := pullbackIso_inv Z X h
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The first projection of `pullbackIso.hom` is the base projection. -/
theorem pullbackIso_hom_fst (Z X : Over B) (h : B' ⟶ B) :
    (pullbackIso Z X h).hom ≫ pullback.fst (toSheaf.map h) (baseMap Z X) =
      baseMap (pullbackObj Z h) (pullbackObj X h) :=
  by
    dsimp [pullbackIso]
    exact pullback.lift_fst _ _ _

/-- The second projection of `pullbackIso.hom` is `toHomSheaf`. -/
theorem pullbackIso_hom_snd (Z X : Over B) (h : B' ⟶ B) :
    (pullbackIso Z X h).hom ≫ pullback.snd (toSheaf.map h) (baseMap Z X) =
      toHomSheaf Z X h :=
  by
    dsimp [pullbackIso]
    exact pullback.lift_snd _ _ _

/-- The square defined by `pullbackIso` is cartesian in fppf sheaves. -/
theorem isPullback (Z X : Over B) (h : B' ⟶ B) :
    IsPullback (baseMap (pullbackObj Z h) (pullbackObj X h))
      (toHomSheaf Z X h) (toSheaf.map h) (baseMap Z X) :=
  by
    apply (IsPullback.of_hasPullback (toSheaf.map h) (baseMap Z X)).of_iso'
      (pullbackIso Z X h) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact pullbackIso_hom_fst Z X h
    · exact pullbackIso_hom_snd Z X h
    · simp
    · simp

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
