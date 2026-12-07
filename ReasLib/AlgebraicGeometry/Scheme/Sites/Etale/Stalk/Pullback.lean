module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPushforward

/-!
# Pullback of étale neighborhoods and abelian stalks

Base change pairs a pointed étale neighborhood of an image geometric point with the
original geometric point. The resulting comparison of abelian stalks computes the
inverse-image adjunct of a sheafified presheaf morphism on canonical germs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The category of lifts from a field-valued point to pulled-back étale objects is initially
small. -/
instance smallEtalePullback_fiberElements_initiallySmall {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (K : Type u) [Field K] (point : Spec (.of K) ⟶ Y') :
    InitiallySmall.{u} ((smallEtalePullback g ⋙
      (Etale.forget Y' ⋙ coyoneda.obj (op (Over.mk point)))).Elements) :=
  smallEtalePullback_fiber_initiallySmall g K point

set_option maxHeartbeats 800000 in
/-- The pairing lift produced by `smallEtaleInverseImage_comapFiberInv` projects to the original lift on `V`. -/
theorem smallEtaleInverseImage_comapFiberInv_fst {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y') (V : Y.Etale)
    (φ : (toSmallEtalePoint (ybar'.map g)).fiber.obj V) :
    ((smallEtaleInverseImage_comapFiberInv g ybar').app V φ).left ≫ pullback.fst V.hom g = φ.left := by
  simp [smallEtaleInverseImage_comapFiberInv, smallEtalePullback_fiberIso,
    Adjunction.compCoyonedaIso, CategoryTheory.Over.mapPullbackAdj,
    MorphismProperty.Over.pullbackCompForgetIso]
  change (pullback.lift φ.left ybar'.hom _ ≫ 𝟙 _) ≫ pullback.fst V.hom g = φ.left
  simp only [Category.comp_id]
  exact pullback.lift_fst _ _ _

/-- The pairing lift produced by `smallEtaleInverseImage_comapFiberInv` projects to `ȳ'` on `Y'`. -/
theorem smallEtaleInverseImage_comapFiberInv_snd {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y') (V : Y.Etale)
    (φ : (toSmallEtalePoint (ybar'.map g)).fiber.obj V) :
    ((smallEtaleInverseImage_comapFiberInv g ybar').app V φ).left ≫
      ((smallEtalePullback g).obj V).hom = ybar'.hom :=
  ((smallEtaleInverseImage_comapFiberInv g ybar').app V φ).w

/-- The reverse fibre map recovers the original lift by composing with `pullback.fst`. -/
theorem smallEtaleInverseImage_comapFiberHom_fst {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y') (V : Y.Etale)
    (ψ : (smallEtalePullback g ⋙ (toSmallEtalePoint ybar').fiber).obj V) :
    ((smallEtaleInverseImage_comapFiberHom g ybar').app V ψ).left = ψ.left ≫ pullback.fst V.hom g :=
  rfl

/-- Projection followed by pairing is the identity on the pulled-back fiber functor. -/
theorem smallEtaleInverseImage_comapFiber_hom_inv_id {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (ybar' : GeometricPoint Y') :
    smallEtaleInverseImage_comapFiberHom g ybar' ≫
      smallEtaleInverseImage_comapFiberInv g ybar' = 𝟙 _ :=
  (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).hom_inv_id

/-- Pairing followed by projection is the identity on the image-point fiber functor. -/
theorem smallEtaleInverseImage_comapFiber_inv_hom_id {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (ybar' : GeometricPoint Y') :
    smallEtaleInverseImage_comapFiberInv g ybar' ≫
      smallEtaleInverseImage_comapFiberHom g ybar' = 𝟙 _ :=
  (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).inv_hom_id

namespace Etale

/-- The étale neighbourhood of `ȳ'` obtained by base change of `(V, v̄)` along `g`,
with pairing lift `(ȳ', v̄)`. -/
noncomputable def pullbackNeighborhood {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (V : GeometricPoint.EtaleNeighborhood (ybar'.map g)) :
    GeometricPoint.EtaleNeighborhood ybar' :=
  Functor.elementsMk _ ((smallEtalePullback g).obj V.toEtale)
    ((smallEtaleInverseImage_comapFiberInv g ybar').app V.toEtale V.2)

/-- The underlying étale object of the pulled-back neighbourhood is the base change of `V`. -/
theorem pullbackNeighborhood_toEtale {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (V : GeometricPoint.EtaleNeighborhood (ybar'.map g)) :
    (pullbackNeighborhood g ybar' V).toEtale = (smallEtalePullback g).obj V.toEtale :=
  rfl

/-- The pairing lift projects to `v̄` on the étale object `V`. -/
theorem pullbackNeighborhood_lift_fst {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (V : GeometricPoint.EtaleNeighborhood (ybar'.map g)) :
    (pullbackNeighborhood g ybar' V).lift ≫ pullback.fst V.toEtale.hom g = V.lift :=
  smallEtaleInverseImage_comapFiberInv_fst g ybar' V.toEtale V.2

/-- The pairing lift projects to `ȳ'` on `Y'`. -/
theorem pullbackNeighborhood_lift_snd {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (V : GeometricPoint.EtaleNeighborhood (ybar'.map g)) :
    (pullbackNeighborhood g ybar' V).lift ≫
      ((smallEtalePullback g).obj V.toEtale).hom = ybar'.hom :=
  ((pullbackNeighborhood g ybar' V).2).w

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Identification of the abelian sheaf fibre of `F` at `ȳ = g ∘ ȳ'` with the fibre of
`g⁻¹ F` at `ȳ'`. -/
noncomputable def pullbackSheafFiberIso {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint (ybar'.map g)).sheafFiber.obj F ≅
      (toSmallEtalePoint ybar').sheafFiber.obj
        (((smallEtalePullback g).sheafPullback AddCommGrpCat.{u}
            Y.smallEtaleTopology Y'.smallEtaleTopology).obj F) :=
  letI : InitiallySmall.{u}
      ((smallEtalePullback g ⋙ (toSmallEtalePoint ybar').fiber).Elements) :=
    smallEtalePullback_fiberElements_initiallySmall g ybar'.K ybar'.hom
  let hp := CoverPreserving.of_isContinuous (smallEtalePullback g)
    Y.smallEtaleTopology Y'.smallEtaleTopology
  let p := (toSmallEtalePoint ybar').comap
    (smallEtalePullback g) hp
  let a : p ⟶ toSmallEtalePoint (ybar'.map g) :=
    ⟨(smallEtalePullback_fiberIso g ybar'.K ybar'.hom).inv⟩
  let b : toSmallEtalePoint (ybar'.map g) ⟶ p :=
    ⟨(smallEtalePullback_fiberIso g ybar'.K ybar'.hom).hom⟩
  let i : (toSmallEtalePoint (ybar'.map g)).sheafFiber.obj F ≅ p.sheafFiber.obj F :=
    { hom := (Hom.sheafFiber a).app F
      inv := (Hom.sheafFiber b).app F
      hom_inv_id := by
        have h : (⟨(smallEtalePullback_fiberIso g ybar'.K ybar'.hom).inv ≫
            (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).hom⟩ :
            toSmallEtalePoint (ybar'.map g) ⟶ toSmallEtalePoint (ybar'.map g)) =
            𝟙 (toSmallEtalePoint (ybar'.map g)) := by
          apply hom_ext
          exact (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).inv_hom_id
        change ((Hom.sheafFiber (A := AddCommGrpCat.{u}) a) ≫
          (Hom.sheafFiber b)).app F = _
        rw [← Hom.sheafFiber_comp]
        exact (congrArg
          (fun (t : toSmallEtalePoint (ybar'.map g) ⟶ toSmallEtalePoint (ybar'.map g)) =>
            (Hom.sheafFiber (A := AddCommGrpCat.{u}) t).app F) h).trans
          (NatTrans.congr_app
            (Hom.sheafFiber_id (A := AddCommGrpCat.{u}) (toSmallEtalePoint (ybar'.map g))) F)
      inv_hom_id := by
        have h : (⟨(smallEtalePullback_fiberIso g ybar'.K ybar'.hom).hom ≫
            (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).inv⟩ : p ⟶ p) = 𝟙 p := by
          apply hom_ext
          exact (smallEtalePullback_fiberIso g ybar'.K ybar'.hom).hom_inv_id
        change ((Hom.sheafFiber (A := AddCommGrpCat.{u}) b) ≫
          (Hom.sheafFiber a)).app F = _
        rw [← Hom.sheafFiber_comp]
        exact (congrArg (fun (t : p ⟶ p) =>
          (Hom.sheafFiber (A := AddCommGrpCat.{u}) t).app F) h).trans
          (NatTrans.congr_app (Hom.sheafFiber_id (A := AddCommGrpCat.{u}) p) F) }
  i ≪≫ ((toSmallEtalePoint ybar').sheafFiberComapIso
    (smallEtalePullback g) hp AddCommGrpCat.{u}).app F

/-- The forward map of `pullbackSheafFiberIso` is the image-to-comap fibre map followed by
the site-point comap comparison. -/
theorem pullbackSheafFiberIso_hom {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (pullbackSheafFiberIso g ybar' F).hom =
      (Hom.sheafFiber ⟨smallEtaleInverseImage_comapFiberInv g ybar'⟩).app F ≫
        ((toSmallEtalePoint ybar').sheafFiberComapIsoOfMorphismOfSites
          (h_small := smallEtalePullback_fiberElements_initiallySmall g ybar'.K ybar'.hom)
          (smallEtalePullback g)
            AddCommGrpCat.{u}).hom.app F :=
  rfl

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem sheafFiberComapIso_germ {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (p : GrothendieckTopology.Point.{u} Y'.smallEtaleTopology)
    [InitiallySmall.{u} ((smallEtalePullback g ⋙ p.fiber).Elements)]
    (S : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (x : p.fiber.obj ((smallEtalePullback g).obj V)) :
    (p.comap (smallEtalePullback g) (CoverPreserving.of_isContinuous (smallEtalePullback g)
      Y.smallEtaleTopology Y'.smallEtaleTopology)).toPresheafFiber V x S.obj ≫
      (p.sheafFiberComapIso (smallEtalePullback g)
        (CoverPreserving.of_isContinuous (smallEtalePullback g)
      Y.smallEtaleTopology Y'.smallEtaleTopology) AddCommGrpCat.{u}).hom.app S =
    (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app S).hom.app (op V) ≫
      p.toPresheafFiber ((smallEtalePullback g).obj V) x
        (((smallEtalePullback g).sheafPullback AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).obj S).obj := by
  let adj := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology Y'.smallEtaleTopology
  let q := p.comap (smallEtalePullback g) (CoverPreserving.of_isContinuous (smallEtalePullback g)
      Y.smallEtaleTopology Y'.smallEtaleTopology)
  let e := p.sheafFiberComapIso (smallEtalePullback g)
    (CoverPreserving.of_isContinuous (smallEtalePullback g)
      Y.smallEtaleTopology Y'.smallEtaleTopology) AddCommGrpCat.{u}
  have h := CategoryTheory.unit_conjugateEquiv_symm
    (adj.comp p.skyscraperSheafAdjunction) q.skyscraperSheafAdjunction (𝟙 _) S
  change (adj.comp p.skyscraperSheafAdjunction).unit.app S ≫ 𝟙 _ =
    q.skyscraperSheafAdjunction.unit.app S ≫
      q.skyscraperSheafFunctor.map (e.hom.app S) at h
  have hh : q.skyscraperSheafAdjunction.homEquiv S _ (e.hom.app S) =
      (adj.comp p.skyscraperSheafAdjunction).unit.app S := by
    rw [Adjunction.homEquiv_unit]
    exact (Category.comp_id _).symm.trans h |>.symm
  have h' := congrArg (fun t => t.hom.app (op V) ≫ Pi.π _ x) hh
  erw [q.skyscraperSheafAdjunction_homEquiv_apply_hom (e.hom.app S),
    q.skyscraperPresheafHomEquiv_app_π, Adjunction.comp_unit_app] at h'
  change q.toPresheafFiber V x S.obj ≫ e.hom.app S =
    ((adj.unit.app S).hom.app (op V) ≫
      (p.skyscraperSheafAdjunction.unit.app _).hom.app
        (op ((smallEtalePullback g).obj V))) ≫ Pi.π _ x at h'
  rw [Category.assoc] at h'
  rw [← p.skyscraperSheafAdjunction.homEquiv_id] at h'
  erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _),
    p.skyscraperPresheafHomEquiv_app_π, Category.comp_id] at h'
  exact h'

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On geometric stalks, `α'` sends the germ of a section `s` of `G` over an étale
neighbourhood `(V, v̄)` of `ȳ = g ∘ ȳ'` to the germ of `α(s)` over the pulled-back
neighbourhood of `ȳ'`. -/
theorem sheafifyPresheafPushforwardAdjoint_stalk {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (ybar' : GeometricPoint Y')
    {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G' : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : G ⟶ (presheafPushforwardAb g).obj G')
    (V : GeometricPoint.EtaleNeighborhood (ybar'.map g)) :
    (toSmallEtalePoint (ybar'.map g)).toPresheafFiber V.toEtale V.2 G ≫
        ((toSmallEtalePoint (ybar'.map g)).presheafToSheafCompSheafFiberIso
            AddCommGrpCat.{u}).inv.app G ≫
          (pullbackSheafFiberIso g ybar'
              ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G)).hom ≫
            (toSmallEtalePoint ybar').sheafFiber.map
              (sheafifyPresheafPushforwardAdjoint g α) =
      α.app (op V.toEtale) ≫
        (toSmallEtalePoint ybar').toPresheafFiber
          (pullbackNeighborhood g ybar' V).toEtale (pullbackNeighborhood g ybar' V).2 G' ≫
          ((toSmallEtalePoint ybar').presheafToSheafCompSheafFiberIso
              AddCommGrpCat.{u}).inv.app G' := by
  let p := toSmallEtalePoint ybar'
  letI : InitiallySmall.{u} ((smallEtalePullback g ⋙ p.fiber).Elements) :=
    smallEtalePullback_fiberElements_initiallySmall g ybar'.K ybar'.hom
  let q := p.comap (smallEtalePullback g) (CoverPreserving.of_isContinuous (smallEtalePullback g)
      Y.smallEtaleTopology Y'.smallEtaleTopology)
  let S := (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G
  let β := sheafifyPresheafPushforwardAdjoint g α
  let x := (pullbackNeighborhood g ybar' V).2
  have hp :
      (toSmallEtalePoint (ybar'.map g)).toPresheafFiber V.toEtale V.2 S.obj ≫
        (Hom.sheafFiber ⟨smallEtaleInverseImage_comapFiberInv g ybar'⟩).app S =
      q.toPresheafFiber V.toEtale x S.obj := by
    exact (toSmallEtalePoint (ybar'.map g)).toPresheafFiber_presheafFiberDesc
      (P := S.obj) _ _ V.toEtale V.2
  have hβ := sheafifyPresheafPushforwardAdjoint_homEquiv g α
  rw [Adjunction.homEquiv_unit] at hβ
  have hβV := congrArg (fun t => t.hom.app (op V.toEtale)) hβ
  have hα := congrArg (fun t => t.app (op V.toEtale))
    (sheafifyPresheafPushforward_commSq g α).w
  change (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app S).hom.app (op V.toEtale) ≫
      β.hom.app (op ((smallEtalePullback g).obj V.toEtale)) =
    (sheafifyPresheafPushforward g α).hom.app (op V.toEtale) at hβV
  change α.app (op V.toEtale) ≫
      (toSheafify Y'.smallEtaleTopology G').app (op ((smallEtalePullback g).obj V.toEtale)) =
    (toSheafify Y.smallEtaleTopology G).app (op V.toEtale) ≫
      (sheafifyPresheafPushforward g α).hom.app (op V.toEtale) at hα
  change (toSmallEtalePoint (ybar'.map g)).toPresheafFiber V.toEtale V.2 G ≫
      (toSmallEtalePoint (ybar'.map g)).presheafFiber.map
        (toSheafify Y.smallEtaleTopology G) ≫
      (pullbackSheafFiberIso g ybar' S).hom ≫ p.sheafFiber.map β =
    α.app (op V.toEtale) ≫ p.toPresheafFiber ((smallEtalePullback g).obj V.toEtale) x G' ≫
      p.presheafFiber.map (toSheafify Y'.smallEtaleTopology G')
  rw [← Category.assoc, (toSmallEtalePoint (ybar'.map g)).toPresheafFiber_naturality]
  rw [pullbackSheafFiberIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hp]
  change (toSheafify Y.smallEtaleTopology G).app (op V.toEtale) ≫
    q.toPresheafFiber V.toEtale x S.obj ≫
      (p.sheafFiberComapIso (smallEtalePullback g)
        (CoverPreserving.of_isContinuous (smallEtalePullback g)
          Y.smallEtaleTopology Y'.smallEtaleTopology) AddCommGrpCat.{u}).hom.app S ≫
      p.sheafFiber.map β = _
  rw [reassoc_of% (sheafFiberComapIso_germ g p S V.toEtale x)]
  erw [p.toPresheafFiber_naturality β.hom]
  simp only [← Category.assoc]
  erw [Category.assoc ((toSheafify Y.smallEtaleTopology G).app (op V.toEtale)),
    hβV, ← hα]
  simp only [Category.assoc, p.toPresheafFiber_naturality]


/-- Along the specified scheme comparison, restriction of a sheaf to the old
geometric fibre becomes restriction of its pullback to the new geometric fibre.
Both identifications are induced by composition of inverse-image adjunctions. -/
def geometricFiberBaseChangeSheafIso {A B A' B' : Scheme.{u}}
    (f : A ⟶ B) (g : B' ⟶ B) (f' : A' ⟶ B') (g' : A' ⟶ A)
    (h_cart : IsPullback g' f' f g) (ybar' : GeometricPoint B')
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :
    (Hom.etaleAbelianSheafPullback
      (Hom.geometricFiberBaseChangeIso f g f' g' h_cart ybar').hom).obj
        ((Hom.etaleAbelianSheafPullback (Hom.geometricFiberToX f (ybar'.map g))).obj F) ≅
      (Hom.etaleAbelianSheafPullback (Hom.geometricFiberToX f' ybar')).obj
        ((Hom.etaleAbelianSheafPullback g').obj F) := by
  let comp {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B) :
      Hom.etaleAbelianSheafPullback p ⋙ Hom.etaleAbelianSheafPullback q ≅
        Hom.etaleAbelianSheafPullback (q ≫ p) := by
    let siteIso : smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) :=
      (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) q p).symm
    exact Adjunction.leftAdjointCompIso
      ((smallEtalePullback p).sheafAdjunctionContinuous AddCommGrpCat.{u}
        A.smallEtaleTopology B.smallEtaleTopology)
      ((smallEtalePullback q).sheafAdjunctionContinuous AddCommGrpCat.{u}
        B.smallEtaleTopology C.smallEtaleTopology)
      ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous AddCommGrpCat.{u}
        A.smallEtaleTopology C.smallEtaleTopology)
      (Functor.sheafPushforwardContinuousComp' siteIso
        AddCommGrpCat.{u} A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)
  exact ((comp (Hom.geometricFiberToX f (ybar'.map g))
      (Hom.geometricFiberBaseChangeIso f g f' g' h_cart ybar').hom).app F) ≪≫
    (eqToIso (congrArg (fun t => (Hom.etaleAbelianSheafPullback t).obj F)
      (Hom.geometricFiberBaseChangeIso_hom_toX f g f' g' h_cart ybar'))) ≪≫
    ((comp g' (Hom.geometricFiberToX f' ybar')).symm.app F)

end Etale

end AlgebraicGeometry.Scheme
