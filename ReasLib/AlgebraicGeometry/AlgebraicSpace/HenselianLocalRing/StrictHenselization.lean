module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.RingTheory.Henselian.StrictHenselization

/-!
# Étale local rings as strict henselizations of henselian local rings

For a decent algebraic space, elementary étale neighbourhood germs induce a
canonical comparison from the henselian local ring to the étale local ring.
The latter is a strict henselization through this comparison.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

/-- An actual lift of a geometric point through an elementary étale neighbourhood
induces a ring homomorphism from its global sections to the étale stalk. -/
noncomputable def etaleLocalRing.germAlongLift {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (lift : GeometricPoint.OverLift xbar U.obj.toSite) :
    Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤) →+*
      etaleLocalRing X xbar :=
  RingCat.Hom.hom
    ((eqToHom
        ((congrArg (fun Y : Scheme.{u} ↦ RingCat.of Γ(Y, ⊤))
            (EtaleNeighborhood.Elementary.toScheme_obj X xbar.image U).symm).trans
          (structureSheaf_obj U.obj.toSite).symm) :
        RingCat.of Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤) ⟶
          (structureSheaf X).obj.obj (op U.obj.toSite)) ≫
      (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U.obj.toSite
        lift (structureSheaf X).obj)

/-- A stalk element is an elementary germ of a section when an actual lift sends
the closed point to the selected neighbourhood point and the section to that element. -/
def etaleLocalRing.IsElementaryGerm {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (s : Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤))
    (a : etaleLocalRing X xbar) : Prop :=
  ∃ lift : GeometricPoint.OverLift xbar U.obj.toSite,
    lift.hom.left (IsLocalRing.closedPoint xbar.K) = U.obj.point ∧
      etaleLocalRing.germAlongLift xbar U lift s = a

/-- Select an actually represented elementary germ, returning zero if no such
germ is represented. -/
noncomputable def etaleLocalRing.elementaryGermValue {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (s : Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤)) :
    etaleLocalRing X xbar := by
  classical
  exact if h : ∃ a, etaleLocalRing.IsElementaryGerm xbar U s a then
    Classical.choose h else 0

/-- Every section of an elementary étale neighbourhood has its selected germ
represented by an actual lift through the selected point. -/
theorem etaleLocalRing.elementaryGermValue_spec {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (s : Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤)) :
    etaleLocalRing.IsElementaryGerm xbar U s
      (etaleLocalRing.elementaryGermValue xbar U s) := by
  classical
  let q := EtaleNeighborhood.residuePoint U.obj
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (p := xbar.toFieldValuedPoint) (q := q) U.property
    (EtaleNeighborhood.residuePoint_mk U.obj).symm).1
  let i : xbar.overObj ⟶ q.overObj := Over.homMk φ.schemeHom φ.fac_structure
  let j : q.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let lift : GeometricPoint.OverLift xbar U.obj.toSite :=
    { hom := i ≫ j
      fac := by
        change yoneda.map (i ≫ j) ≫ U.obj.hom = xbar.hom
        rw [Functor.map_comp, Category.assoc]
        exact φ.fac_hom }
  have hpoint : lift.hom.left (IsLocalRing.closedPoint xbar.K) = U.obj.point :=
    Scheme.fromSpecResidueField_apply U.obj.point _
  have hex : ∃ a, etaleLocalRing.IsElementaryGerm xbar U s a :=
    ⟨etaleLocalRing.germAlongLift xbar U lift s, lift, hpoint, rfl⟩
  unfold etaleLocalRing.elementaryGermValue
  rw [dif_pos hex]
  exact Classical.choose_spec hex

set_option backward.isDefEq.respectTransparency false in
/-- Two actual lifts through the selected elementary neighbourhood point give
the same germ of each section. -/
theorem etaleLocalRing.elementaryGermValue_unique {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (s : Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤))
    {a b : etaleLocalRing X xbar}
    (ha : etaleLocalRing.IsElementaryGerm xbar U s a)
    (hb : etaleLocalRing.IsElementaryGerm xbar U s b) : a = b := by
  obtain ⟨la, hla, rfl⟩ := ha
  obtain ⟨lb, hlb, rfl⟩ := hb
  let q := EtaleNeighborhood.residuePoint U.obj
  let j : q.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  have factor (l : GeometricPoint.OverLift xbar U.obj.toSite)
      (hl : l.hom.left (IsLocalRing.closedPoint xbar.K) = U.obj.point) :
      ∃ i : xbar.overObj ⟶ q.overObj, i ≫ j = l.hom := by
    let p := Scheme.FieldValuedPoint.of xbar.K l.hom.left
    let r := p.toResiduePoint ≫
      Spec.map (U.obj.scheme.residueFieldCongr hl.symm).hom
    have hr : r ≫ U.obj.scheme.fromSpecResidueField U.obj.point = l.hom.left := by
      dsimp [r]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
      exact p.toResiduePoint_comp
    refine ⟨Over.homMk r ?_, ?_⟩
    · change r ≫ (U.obj.scheme.fromSpecResidueField U.obj.point ≫ U.obj.toOver.hom) =
        xbar.structureHom
      rw [← Category.assoc, hr]
      exact Over.w l.hom
    · exact Over.OverMorphism.ext hr
  obtain ⟨ia, hia⟩ := factor la hla
  obtain ⟨ib, hib⟩ := factor lb hlb
  have fac (l : GeometricPoint.OverLift xbar U.obj.toSite)
      (i : xbar.overObj ⟶ q.overObj) (hi : i ≫ j = l.hom) :
      ofOverMap i ≫ q.hom = xbar.hom := by
    change yoneda.map i ≫ (yoneda.map j ≫ U.obj.hom) = xbar.hom
    rw [← Category.assoc, ← Functor.map_comp, hi]
    exact l.fac
  letI : Mono q.hom := U.property
  have he : ia = ib := yoneda.map_injective
    ((cancel_mono q.hom).mp ((fac la ia hia).trans (fac lb ib hib).symm))
  have hl : la = lb := by
    have hh : la.hom = lb.hom := by rw [← hia, ← hib, he]
    cases la
    cases lb
    cases hh
    rfl
  rw [hl]

/-- Global sections of an elementary étale neighbourhood map canonically to
their germs in the étale local ring. -/
noncomputable def etaleLocalRing.germ {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image) :
    Γ((EtaleNeighborhood.Elementary.toScheme X xbar.image).obj U, ⊤) →+*
      etaleLocalRing X xbar := by
  let f := etaleLocalRing.elementaryGermValue xbar U
  have laws : f 1 = 1 ∧ (∀ a b, f (a * b) = f a * f b) ∧
      f 0 = 0 ∧ (∀ a b, f (a + b) = f a + f b) := by
    obtain ⟨lift, hpoint, _⟩ := etaleLocalRing.elementaryGermValue_spec xbar U 0
    have hf (s) : f s = etaleLocalRing.germAlongLift xbar U lift s :=
      etaleLocalRing.elementaryGermValue_unique xbar U s
        (etaleLocalRing.elementaryGermValue_spec xbar U s) ⟨lift, hpoint, rfl⟩
    exact ⟨by simp only [hf, map_one], by intros; simp only [hf, map_mul],
      by simp only [hf, map_zero], by intros; simp only [hf, map_add]⟩
  exact
    { toFun := f
      map_one' := laws.1
      map_mul' := laws.2.1
      map_zero' := laws.2.2.1
      map_add' := laws.2.2.2 }

/-- The canonical germ agrees with the stalk coprojection along every actual
lift whose closed point maps to the selected elementary neighbourhood point. -/
theorem etaleLocalRing.germ_eq_of_lift {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image)
    (lift : GeometricPoint.OverLift xbar U.obj.toSite)
    (hpoint : lift.hom.left (IsLocalRing.closedPoint xbar.K) = U.obj.point) :
    etaleLocalRing.germ xbar U = etaleLocalRing.germAlongLift xbar U lift :=
  by
    apply RingHom.ext
    intro s
    exact etaleLocalRing.elementaryGermValue_unique xbar U s
      (etaleLocalRing.elementaryGermValue_spec xbar U s) ⟨lift, hpoint, rfl⟩

/-- Restricting a section along a pointed elementary neighbourhood map preserves
its canonical germ. -/
theorem etaleLocalRing.germ_naturality {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] (xbar : GeometricPoint X)
    {U V : EtaleNeighborhood.Elementary X xbar.image} (f : U ⟶ V) :
    (etaleLocalRing.germ xbar U).comp
        (Scheme.Γ.map (EtaleNeighborhood.Elementary.Hom.schemeHom f).op).hom =
      etaleLocalRing.germ xbar V := by
  obtain ⟨lift, hpoint, _⟩ := etaleLocalRing.elementaryGermValue_spec xbar U 0
  let liftV := GeometricPoint.OverLift.map
    (EtaleNeighborhood.Elementary.Hom.toSiteHom f) lift
  have hpointV : liftV.hom.left (IsLocalRing.closedPoint xbar.K) = V.obj.point := by
    change (EtaleNeighborhood.Elementary.Hom.schemeHom f)
      (lift.hom.left (IsLocalRing.closedPoint xbar.K)) = V.obj.point
    rw [hpoint]
    exact EtaleNeighborhood.Elementary.Hom.map_point f
  rw [etaleLocalRing.germ_eq_of_lift xbar U lift hpoint,
    etaleLocalRing.germ_eq_of_lift xbar V liftV hpointV]
  apply RingHom.ext
  intro s
  exact RingHom.congr_fun (congrArg RingCat.Hom.hom
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_w
      (EtaleNeighborhood.Elementary.Hom.toSiteHom f) lift (structureSheaf X).obj)) s

/-- Canonical comparison from the henselian local ring at the image of a geometric point
to the étale local ring at that geometric point, induced by germs of elementary étale
neighbourhoods. -/
noncomputable def etaleLocalRing.fromHenselianLocalRing {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X) :
    henselianLocalRing X xbar.image →+* etaleLocalRing X xbar :=
  ULift.ringEquiv.toRingHom.comp
    (colimit.desc (EtaleNeighborhood.Elementary.sections X xbar.image)
        { pt :=
            (CommRingCat.universeLift.{u, u + 1}).obj
              (CommRingCat.of (etaleLocalRing X xbar))
          ι :=
            { app := fun j ↦
                (CommRingCat.universeLift.{u, u + 1}).map
                  (CommRingCat.ofHom
                    (etaleLocalRing.germ xbar (ULiftHom.objDown j).unop))
              naturality := by
                intro i j f
                apply CommRingCat.hom_ext
                apply RingHom.ext
                intro s
                exact congrArg ULift.up
                  (RingHom.congr_fun (etaleLocalRing.germ_naturality xbar f.down.unop)
                    s.down) } }).hom

/-- The étale local ring is canonically an algebra over the henselian local ring
at the image point through elementary neighbourhood germs. -/
noncomputable instance etaleLocalRing.instAlgebraHenselianLocalRing {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X) :
    Algebra (henselianLocalRing X xbar.image) (etaleLocalRing X xbar) :=
  (etaleLocalRing.fromHenselianLocalRing xbar).toAlgebra

/-- The étale local ring at a geometric point is a strict henselization of the
henselian local ring at the image point. -/
instance etaleLocalRing.instIsStrictHenselizationOf {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X) :
    IsStrictHenselizationOf (henselianLocalRing X xbar.image) (etaleLocalRing X xbar) :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison recovers the germ of global sections of an elementary
étale neighbourhood after composing with the colimit coprojection. -/
theorem etaleLocalRing.fromHenselianLocalRing_comp_ι {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X)
    (U : EtaleNeighborhood.Elementary X xbar.image) :
    (etaleLocalRing.fromHenselianLocalRing xbar).comp
        (henselianLocalRing.ι X xbar.image U) =
      etaleLocalRing.germ xbar U :=
  by
    apply RingHom.ext
    intro s
    let c : Cocone (EtaleNeighborhood.Elementary.sections X xbar.image) :=
      { pt := (CommRingCat.universeLift.{u, u + 1}).obj
          (CommRingCat.of (etaleLocalRing X xbar))
        ι :=
          { app := fun j ↦ (CommRingCat.universeLift.{u, u + 1}).map
              (CommRingCat.ofHom (etaleLocalRing.germ xbar (ULiftHom.objDown j).unop))
            naturality := by
              intro i j f
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro a
              exact congrArg ULift.up
                (RingHom.congr_fun (etaleLocalRing.germ_naturality xbar f.down.unop)
                  a.down) } }
    exact congrArg ULift.down (RingHom.congr_fun
      (congrArg CommRingCat.Hom.hom (colimit.ι_desc c (ULiftHom.objUp (op U))))
      (ULift.up s))

/-- The structural algebra map from the henselian local ring to the étale local
ring is the canonical comparison induced by germs. -/
theorem etaleLocalRing.algebraMap_fromHenselianLocalRing {S : Scheme.{u}}
    {X : AlgebraicSpace S} [IsDecent X] (xbar : GeometricPoint X) :
    algebraMap (henselianLocalRing X xbar.image) (etaleLocalRing X xbar) =
      etaleLocalRing.fromHenselianLocalRing xbar :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
