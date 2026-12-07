module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace FieldExtension.Galois

/-- The Galois group, viewed as a one-object category, acts contravariantly on the
field-extension base change through its canonical scheme automorphisms. -/
noncomputable def actionFunctor
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    SingleObj (Gal(K/k)) ⥤ Scheme.{u}ᵒᵖ where
  obj _ := .op (FieldExtension.baseChange k K f)
  map σ := (map k K f σ).op
  map_id _ := by
    rw [FieldExtension.Galois.map_one]
    rfl
  map_comp σ τ := by
    rw [SingleObj.comp_as_mul, FieldExtension.Galois.map_mul]
    rfl

/-- The action functor sends a Galois element to the corresponding
base-change automorphism. -/
theorem actionFunctor_map
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (σ : Gal(K/k)) :
    (actionFunctor k K f).map (SingleObj.toEnd (Gal(K/k)) σ) =
      (map k K f σ).op := rfl

end FieldExtension.Galois

namespace Scheme.QCoh.Galois

/-- A specified object of the chosen terminal category in `Cat`. -/
noncomputable def terminalPoint : (⊤_ Cat.{v, u}) :=
  (Limits.terminalIsTerminal.from
    (Cat.of (ShrinkHoms.{u} PUnit.{u + 1}) : Cat.{v, u})).toFunctor.obj
      (ShrinkHoms.toShrinkHoms PUnit.unit)

/-- The constant terminal-category pseudofunctor on the one-object Galois category. -/
def terminalPseudofunctor
    (k K : Type u) [Field k] [Field K] [Algebra k K] :
    LocallyDiscrete (SingleObj (Gal(K/k))) ⥤ᵖ Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun _ ↦ (⊤_ Cat))
    (fun _ ↦ 𝟙 _)
    (fun _ ↦ Iso.refl _)
    (fun _ _ ↦ (λ_ (𝟙 _)).symm)
    (fun _ _ _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)

/-- The morphism in the locally discrete one-object category corresponding to a
Galois element. -/
def index
    (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Gal(K/k)) :
    (LocallyDiscrete.mk (SingleObj.star (Gal(K/k))) ⟶
      LocallyDiscrete.mk (SingleObj.star (Gal(K/k)))) :=
  (SingleObj.toEnd (Gal(K/k)) σ).toLoc

/-- Galois multiplication agrees with composition of the corresponding index
morphisms. -/
theorem index_mul
    (k K : Type u) [Field k] [Field K] [Algebra k K] (σ τ : Gal(K/k)) :
    index k K σ ≫ index k K τ = index k K (τ * σ) := by
  rfl

/-- The pseudofunctorial action of `Gal(K/k)` on quasi-coherent modules over the
field-extension base change of `X`. -/
noncomputable def action
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    LocallyDiscrete (SingleObj (Gal(K/k))) ⥤ᵖ Cat :=
  (FieldExtension.Galois.actionFunctor k K f).toPseudofunctor.comp QCoh.pseudofunctor

/-- The action of `σ` on the unique fibre is pullback along the Galois-induced
automorphism `FieldExtension.Galois.map k K f σ`. -/
theorem action_map
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : Gal(K/k)) :
    ((action k K f).map (index k K σ)).toFunctor =
      QCoh.pullback (FieldExtension.Galois.map k K f σ) := by
  rfl

/-- In the opposite scheme category, the base-change projection followed by a
Galois action morphism is again the base-change projection. -/
theorem projection_comp
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : Gal(K/k)) :
    (FieldExtension.toSource k K f).op.toLoc ≫
        (FieldExtension.Galois.map k K f σ).op.toLoc =
      (FieldExtension.toSource k K f).op.toLoc := by
  simpa only [← Quiver.Hom.comp_toLoc, Category.assoc, Quiver.Hom.toLoc_as,
    CategoryTheory.op_comp] using
    congrArg (fun g ↦ g.op.toLoc)
      (FieldExtension.Galois.map_toSource k K f σ)

/-- The canonical comparison from pullback to `X_K` to its further pullback by
the Galois automorphism `f_σ`. -/
noncomputable def restrictionTransition
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (F : QCoh X) (σ : Gal(K/k)) :
    (QCoh.pullback (FieldExtension.toSource k K f)).obj F ≅
      (QCoh.pullback (FieldExtension.Galois.map k K f σ)).obj
        ((QCoh.pullback (FieldExtension.toSource k K f)).obj F) :=
  ((QCoh.pullbackEqIso (FieldExtension.Galois.map_toSource k K f σ).symm) ≪≫
    QCoh.pullbackCompIso (FieldExtension.Galois.map k K f σ)
      (FieldExtension.toSource k K f)).app F

/-- The identity comparison for the Galois pullback action. -/
noncomputable def identityIso
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    QCoh.pullback (FieldExtension.Galois.map k K f 1) ≅
      𝟭 (QCoh (FieldExtension.baseChange k K f)) :=
  Cat.Hom.toNatIso
    ((action k K f).mapId (LocallyDiscrete.mk (SingleObj.star (Gal(K/k)))))

/-- The composition comparison identifies pullback by `f_(στ)` with pullback
first by `f_τ` and then by `f_σ`. -/
noncomputable def compositionIso
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ τ : Gal(K/k)) :
    QCoh.pullback (FieldExtension.Galois.map k K f (σ * τ)) ≅
      QCoh.pullback (FieldExtension.Galois.map k K f τ) ⋙
        QCoh.pullback (FieldExtension.Galois.map k K f σ) :=
  Cat.Hom.toNatIso
    (((action k K f).map₂Iso (eqToIso (index_mul k K τ σ).symm)).trans
      ((action k K f).mapComp (index k K τ) (index k K σ)))

/-- The category of Galois descent systems on the field-extension base change of `X`.
Its objects are pseudocones, hence a quasi-coherent module together with coherent
pullback isomorphisms indexed by `Gal(K/k)`. -/
noncomputable def DescentData
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : Type (u + 1) :=
  Pseudofunctor.StrongTrans (terminalPseudofunctor k K) (action k K f)

/-- Galois descent systems carry the canonical category of strong transformations
and modifications. -/
instance descentDataCategory
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    Category (DescentData k K f) :=
  Pseudofunctor.StrongTrans.homCategory

namespace DescentData

/-- The quasi-coherent module underlying a Galois descent system. -/
noncomputable def underlying
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    (D : DescentData k K f) : QCoh (FieldExtension.baseChange k K f) :=
  (D.app (LocallyDiscrete.mk (SingleObj.star (Gal(K/k))))).toFunctor.obj
    terminalPoint

/-- The transition isomorphism `φ_σ : 𝒜 ≅ f_σ^* 𝒜` carried by a Galois
descent system. -/
noncomputable def transitionIso
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    (D : DescentData k K f) (σ : Gal(K/k)) :
    underlying k K D ≅
      (QCoh.pullback (FieldExtension.Galois.map k K f σ)).obj (underlying k K D) :=
  (Cat.Hom.toNatIso
    (D.naturality (index k K σ))).app
    terminalPoint

/-- The morphism of underlying quasi-coherent modules carried by a morphism of
Galois descent systems. -/
noncomputable def underlyingMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {D E : DescentData k K f} (a : D ⟶ E) :
    underlying k K D ⟶ underlying k K E :=
  (a.as.app (LocallyDiscrete.mk (SingleObj.star (Gal(K/k))))).toNatTrans.app
    terminalPoint

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity transition is the inverse of the action's identity comparison. -/
theorem transitionIso_one
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    (D : DescentData k K f) :
    (transitionIso k K D 1).hom ≫
        (identityIso k K f).hom.app (underlying k K D) =
      𝟙 (underlying k K D) := by
  have h := congrArg (fun t ↦ t.toNatTrans.app terminalPoint)
    (D.naturality_id (LocallyDiscrete.mk (SingleObj.star (Gal(K/k)))))
  simp [terminalPseudofunctor, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The transition isomorphisms satisfy the Galois cocycle, with the canonical
pseudofunctor composition comparison made explicit. -/
theorem transitionIso_mul
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    (D : DescentData k K f) (σ τ : Gal(K/k)) :
    (transitionIso k K D (σ * τ)).hom ≫
        (compositionIso k K f σ τ).hom.app (underlying k K D) =
      (transitionIso k K D σ).hom ≫
        (QCoh.pullback (FieldExtension.Galois.map k K f σ)).map
          (transitionIso k K D τ).hom := by
  have h := congrArg (fun t ↦ t.toNatTrans.app terminalPoint)
    (D.naturality_comp (index k K τ) (index k K σ))
  simp [terminalPseudofunctor, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  have hc : (action k K f).map₂Iso (eqToIso (index_mul k K τ σ).symm) =
      Iso.refl ((action k K f).map (index k K (σ * τ))) := by
    change (action k K f).map₂Iso (Iso.refl (index k K (σ * τ))) = _
    simp only [PrelaxFunctor.map₂Iso, Functor.mapIso_refl]
    rfl
  simp only [compositionIso, hc, Iso.refl_trans]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms of Galois descent systems commute with every transition
isomorphism. -/
theorem hom_compatibility
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {D E : DescentData k K f} (a : D ⟶ E) (σ : Gal(K/k)) :
    underlyingMap k K a ≫ (transitionIso k K E σ).hom =
      (transitionIso k K D σ).hom ≫
        (QCoh.pullback (FieldExtension.Galois.map k K f σ)).map
          (underlyingMap k K a) := by
  have h := congrArg (fun t ↦ t.toNatTrans.app terminalPoint)
    (a.as.naturality (index k K σ))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  exact h

end DescentData

attribute [local instance_reducible] CategoryTheory.Cat

private theorem invariant_map_comp {C : Type*} [Category C]
    (P : LocallyDiscrete C ⥤ᵒᵖᴸ Cat.{v, u})
    {x y : LocallyDiscrete C} (p : x ⟶ y) (s t q : y ⟶ y)
    (hs : p ≫ s = p) (ht : p ≫ t = p) (hq : p ≫ q = p)
    (hst : q = s ≫ t) :
    (P.map₂ (eqToHom hq.symm) ≫ P.mapComp p q) ≫
      P.map p ◁ (P.map₂ (eqToHom hst) ≫ P.mapComp s t) =
    (P.map₂ (eqToHom ht.symm) ≫ P.mapComp p t) ≫
      (P.map₂ (eqToHom hs.symm) ≫ P.mapComp p s) ▷ P.map t ≫
        (α_ (P.map p) (P.map s) (P.map t)).hom := by
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← P.mapComp_naturality_right_assoc, P.mapComp_assoc_right]
  rw [← P.map₂_comp_assoc, ← P.map₂_comp_assoc]
  have h : (eqToHom hq.symm ≫ p ◁ eqToHom hst) ≫ (α_ p s t).inv =
      eqToHom ht.symm ≫ (eqToHom hs.symm ▷ t) := Subsingleton.elim _ _
  rw [h, P.map₂_comp, Category.assoc, P.mapComp_naturality_left_assoc]
  simp only [Bicategory.comp_whiskerRight, Category.assoc]


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem invariant_map_comp_app {C : Type*} [Category C]
    (P : LocallyDiscrete C ⥤ᵒᵖᴸ Cat.{v, u})
    {x y : LocallyDiscrete C} (p : x ⟶ y) (s t q : y ⟶ y)
    (hs : p ≫ s = p) (ht : p ≫ t = p) (hq : p ≫ q = p)
    (hst : q = s ≫ t) (F : P.obj x) :
    ((P.map₂ (eqToHom hq.symm)).toNatTrans.app F ≫
        (P.mapComp p q).toNatTrans.app F) ≫
          ((P.map₂ (eqToHom hst)).toNatTrans.app ((P.map p).toFunctor.obj F) ≫
            (P.mapComp s t).toNatTrans.app ((P.map p).toFunctor.obj F)) =
      ((P.map₂ (eqToHom ht.symm)).toNatTrans.app F ≫
        (P.mapComp p t).toNatTrans.app F) ≫
          (P.map t).toFunctor.map
            ((P.map₂ (eqToHom hs.symm)).toNatTrans.app F ≫
              (P.mapComp p s).toNatTrans.app F) := by
  have h := congrArg (fun a ↦ a.toNatTrans.app F)
    (invariant_map_comp P p s t q hs ht hq hst)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, CategoryTheory.Functor.associator_hom_app,
    CategoryTheory.Functor.comp_obj] at h
  exact h.trans ((Category.assoc _ _ _).symm.trans (Category.comp_id _))


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComparison_hom_app
    {U V : Scheme.{u}} (p : U ⟶ V) (s : U ⟶ U) (hp : s ≫ p = p)
    (F : QCoh V) :
    (((QCoh.pullbackEqIso hp.symm) ≪≫ QCoh.pullbackCompIso s p).app F).hom =
      (QCoh.pseudofunctor.map₂
        (a := LocallyDiscrete.mk (Opposite.op V))
        (b := LocallyDiscrete.mk (Opposite.op U))
        (f := p.op.toLoc) (g := p.op.toLoc ≫ s.op.toLoc)
        (eqToHom (congrArg (fun q : U ⟶ V ↦ q.op.toLoc) hp.symm))).toNatTrans.app F ≫
        (QCoh.pseudofunctor.mapComp
          (a := LocallyDiscrete.mk (Opposite.op V))
          (b := LocallyDiscrete.mk (Opposite.op U))
          (c := LocallyDiscrete.mk (Opposite.op U))
          p.op.toLoc s.op.toLoc).hom.toNatTrans.app F := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictionTransition_hom_native
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (F : QCoh X) (σ : Gal(K/k)) :
    (restrictionTransition k K f F σ).hom =
      (QCoh.pseudofunctor.map₂
        (a := LocallyDiscrete.mk (Opposite.op X))
        (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
        (f := (FieldExtension.toSource k K f).op.toLoc)
        (g := (FieldExtension.toSource k K f).op.toLoc ≫
          (FieldExtension.Galois.map k K f σ).op.toLoc)
        (eqToHom (projection_comp k K f σ).symm)).toNatTrans.app F ≫
        (QCoh.pseudofunctor.mapComp
          (a := LocallyDiscrete.mk (Opposite.op X))
          (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (c := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (FieldExtension.toSource k K f).op.toLoc
          (FieldExtension.Galois.map k K f σ).op.toLoc).hom.toNatTrans.app F := by
  exact pullbackComparison_hom_app (FieldExtension.toSource k K f)
    (FieldExtension.Galois.map k K f σ)
    (FieldExtension.Galois.map_toSource k K f σ) F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem functor_comp_mapComp_hom {D C : Type*} [Category D] [Category C]
    (L : D ⥤ C) (P : LocallyDiscrete C ⥤ᵖ Cat.{v, u})
    {a b c : D} (s : a ⟶ b) (t : b ⟶ c) :
    ((L.toPseudofunctor.comp P).mapComp s.toLoc t.toLoc).hom =
      (P.map₂
        (a := LocallyDiscrete.mk (L.obj a))
        (b := LocallyDiscrete.mk (L.obj c))
        (f := (L.map (s ≫ t)).toLoc)
        (g := (L.map s).toLoc ≫ (L.map t).toLoc)
        (eqToHom (congrArg (fun q ↦ q.toLoc) (L.map_comp s t)))) ≫
        (P.mapComp (a := LocallyDiscrete.mk (L.obj a))
          (b := LocallyDiscrete.mk (L.obj b))
          (c := LocallyDiscrete.mk (L.obj c))
          (L.map s).toLoc (L.map t).toLoc).hom := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem action_mapComp_hom_native_cell
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {i j l : LocallyDiscrete (SingleObj (Gal(K/k)))}
    (σ : i ⟶ j) (τ : j ⟶ l) :
    ((action k K f).mapComp σ τ).hom =
      (QCoh.pseudofunctor.map₂
        (a := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
        (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
        (f := (FieldExtension.Galois.map k K f (@Mul.mul (Gal(K/k)) _ τ.as σ.as)).op.toLoc)
        (g := (FieldExtension.Galois.map k K f σ.as).op.toLoc ≫
          (FieldExtension.Galois.map k K f τ.as).op.toLoc)
        (eqToHom (congrArg (fun a ↦ a.op.toLoc)
          (FieldExtension.Galois.map_mul k K f τ.as σ.as)))) ≫
        (QCoh.pseudofunctor.mapComp
          (a := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (c := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (FieldExtension.Galois.map k K f σ.as).op.toLoc
          (FieldExtension.Galois.map k K f τ.as).op.toLoc).hom := by
  exact functor_comp_mapComp_hom (FieldExtension.Galois.actionFunctor k K f)
    QCoh.pseudofunctor
    (a := i.as) (b := j.as) (c := l.as) σ.as τ.as

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem action_mapComp_hom_native
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (A : QCoh (FieldExtension.baseChange k K f))
    {i j l : LocallyDiscrete (SingleObj (Gal(K/k)))}
    (σ : i ⟶ j) (τ : j ⟶ l) :
    ((action k K f).mapComp σ τ).hom.toNatTrans.app A =
      (QCoh.pseudofunctor.map₂
        (a := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
        (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
        (f := (FieldExtension.Galois.map k K f (@Mul.mul (Gal(K/k)) _ τ.as σ.as)).op.toLoc)
        (g := (FieldExtension.Galois.map k K f σ.as).op.toLoc ≫
          (FieldExtension.Galois.map k K f τ.as).op.toLoc)
        (eqToHom (congrArg (fun a ↦ a.op.toLoc)
          (FieldExtension.Galois.map_mul k K f τ.as σ.as)))).toNatTrans.app A ≫
        (QCoh.pseudofunctor.mapComp
          (a := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (b := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (c := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
          (FieldExtension.Galois.map k K f σ.as).op.toLoc
          (FieldExtension.Galois.map k K f τ.as).op.toLoc).hom.toNatTrans.app A := by
  have h := congrArg (fun η ↦ η.toNatTrans.app A)
    (action_mapComp_hom_native_cell k K f σ τ)
  simpa only [Cat.Hom₂.comp_app] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem action_map_map
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {i j : LocallyDiscrete (SingleObj (Gal(K/k)))} (σ : i ⟶ j)
    {A B : QCoh (FieldExtension.baseChange k K f)} (a : A ⟶ B) :
    ((action k K f).map σ).toFunctor.map a =
      (QCoh.pullback (FieldExtension.Galois.map k K f σ.as)).map a := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictionTransition_comp_coherence
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (F : QCoh X)
    {i j l : LocallyDiscrete (SingleObj (Gal(K/k)))}
    (σ : i ⟶ j) (τ : j ⟶ l) :
    (restrictionTransition k K f F (@Mul.mul (Gal(K/k)) _ τ.as σ.as)).hom ≫
        ((action k K f).mapComp σ τ).hom.toNatTrans.app
          ((QCoh.pullback (FieldExtension.toSource k K f)).obj F) =
      (restrictionTransition k K f F τ.as).hom ≫
        (QCoh.pullback (FieldExtension.Galois.map k K f τ.as)).map
          (restrictionTransition k K f F σ.as).hom := by
  have h := invariant_map_comp_app QCoh.pseudofunctor.toOplax
    (x := LocallyDiscrete.mk (Opposite.op X))
    (y := LocallyDiscrete.mk (Opposite.op (FieldExtension.baseChange k K f)))
    (FieldExtension.toSource k K f).op.toLoc
    (FieldExtension.Galois.map k K f σ.as).op.toLoc
    (FieldExtension.Galois.map k K f τ.as).op.toLoc
    (FieldExtension.Galois.map k K f (@Mul.mul (Gal(K/k)) _ τ.as σ.as)).op.toLoc
    (projection_comp k K f σ.as) (projection_comp k K f τ.as)
    (projection_comp k K f (@Mul.mul (Gal(K/k)) _ τ.as σ.as))
    (congrArg (fun a ↦ a.op.toLoc) (FieldExtension.Galois.map_mul k K f τ.as σ.as)) F
  simp only [restrictionTransition_hom_native, action_mapComp_hom_native]
  dsimp only [QCoh.pullback, Pseudofunctor.toOplax] at h ⊢
  apply ObjectProperty.hom_ext
  exact congrArg (fun m ↦ m.hom) h

private theorem invariant_map_id {C : Type*} [Category C]
    (P : LocallyDiscrete C ⥤ᵒᵖᴸ Cat.{v, u})
    {x y : LocallyDiscrete C} (p : x ⟶ y) (s : y ⟶ y)
    (hs : s = 𝟙 y) (hp : p ≫ s = p) :
    (P.map₂ (eqToHom hp.symm) ≫ P.mapComp p s) ≫
      P.map p ◁ (P.map₂ (eqToHom hs) ≫ P.mapId y) ≫
        (ρ_ (P.map p)).hom = 𝟙 (P.map p) := by
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← P.mapComp_naturality_right_assoc, ← P.map₂_rightUnitor]
  rw [← P.map₂_comp_assoc, ← P.map₂_comp]
  have h : (eqToHom hp.symm ≫ p ◁ eqToHom hs) ≫ (ρ_ p).hom = 𝟙 p :=
    Subsingleton.elim _ _
  rw [h, P.map₂_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The canonical Galois descent system obtained by restricting a quasi-coherent
module from `X` to its field-extension base change. -/
noncomputable def restrictionObj
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (F : QCoh X) :
    DescentData k K f where
  app _ := Cat.Hom.ofFunctor <|
    (Functor.const (⊤_ Cat)).obj
      ((QCoh.pullback (FieldExtension.toSource k K f)).obj F)
  naturality σ := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun _ ↦ restrictionTransition k K f F σ.as) (fun _ ↦ by
      change 𝟙 _ ≫ (restrictionTransition k K f F σ.as).hom =
        (restrictionTransition k K f F σ.as).hom ≫
          (QCoh.pullback (FieldExtension.Galois.map k K f σ.as)).map (𝟙 _)
      simp)
  naturality_naturality := by
    intro a b σ τ η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have h : η = 𝟙 σ := Subsingleton.elim _ _
    rw [h]
    simp
  naturality_id := by
    intro i
    rcases i with ⟨⟨⟩⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have h := invariant_map_id QCoh.pseudofunctor.toOplax
      (FieldExtension.toSource k K f).op.toLoc
      (FieldExtension.Galois.map k K f 1).op.toLoc
      (by rw [FieldExtension.Galois.map_one]; rfl)
      (projection_comp k K f 1)
    have hc := congrArg (fun t ↦ t.toNatTrans.app F) h
    simp [restrictionTransition, QCoh.pullbackEqIso, QCoh.pullbackCompIso,
      action, terminalPseudofunctor, Pseudofunctor.toOplax,
      Cat.Hom.toNatIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app] at hc ⊢
    exact hc
  naturality_comp := by
    intro i j l σ τ
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have hc := restrictionTransition_comp_coherence k K f F σ τ
    simp [terminalPseudofunctor, LocallyDiscrete.comp_as,
      SingleObj.comp_as_mul, action_map_map, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app] at hc ⊢
    apply ObjectProperty.hom_ext
    exact congrArg (fun m ↦ m.hom) hc

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction carries a morphism on `X` to the compatible morphism of its
canonical Galois descent systems. -/
noncomputable def restrictionMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {F H : QCoh X} (a : F ⟶ H) :
    restrictionObj k K f F ⟶ restrictionObj k K f H where
  as :=
    { app := fun _ ↦ Cat.Hom₂.ofNatTrans
        { app := fun _ ↦
            (QCoh.pullback (FieldExtension.toSource k K f)).map a
          naturality := fun _ _ g ↦ by
            change 𝟙 _ ≫ (QCoh.pullback (FieldExtension.toSource k K f)).map a =
              (QCoh.pullback (FieldExtension.toSource k K f)).map a ≫ 𝟙 _
            simp }
      naturality := by
        intro i j σ
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext x
        change (QCoh.pullback (FieldExtension.toSource k K f)).map a ≫
            (restrictionTransition k K f H σ.as).hom =
          (restrictionTransition k K f F σ.as).hom ≫
            (QCoh.pullback (FieldExtension.Galois.map k K f σ.as)).map
              ((QCoh.pullback (FieldExtension.toSource k K f)).map a)
        exact (((QCoh.pullbackEqIso
          (FieldExtension.Galois.map_toSource k K f σ.as).symm) ≪≫
            QCoh.pullbackCompIso (FieldExtension.Galois.map k K f σ.as)
              (FieldExtension.toSource k K f)).hom.naturality a) }

/-- Restriction from quasi-coherent modules on `X` to Galois descent systems on
the field-extension base change. -/
noncomputable def restriction
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    QCoh X ⥤ DescentData k K f where
  obj := restrictionObj k K f
  map := restrictionMap k K f
  map_id := by
    intro F
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro i
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (QCoh.pullback (FieldExtension.toSource k K f)).map (𝟙 F) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  map_comp := by
    intro F H I a b
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro i
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (QCoh.pullback (FieldExtension.toSource k K f)).map (a ≫ b) =
      (QCoh.pullback (FieldExtension.toSource k K f)).map a ≫
        (QCoh.pullback (FieldExtension.toSource k K f)).map b
    exact CategoryTheory.Functor.map_comp _ _ _

namespace restriction

/-- The underlying object of the canonical restricted system is ordinary
pullback along `X_K ⟶ X`. -/
theorem obj_underlying
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (F : QCoh X) :
    DescentData.underlying k K ((restriction k K f).obj F) =
      (QCoh.pullback (FieldExtension.toSource k K f)).obj F := by
  rfl

/-- The transition of a restricted object is the canonical pullback comparison. -/
theorem obj_transitionIso
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (F : QCoh X) (σ : Gal(K/k)) :
    DescentData.transitionIso k K ((restriction k K f).obj F) σ =
      restrictionTransition k K f F σ := by
  rfl

/-- Finite Galois fpqc descent makes the restriction functor an equivalence. -/
instance isEquivalence
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    (restriction k K f).IsEquivalence := sorry

end restriction

end Scheme.QCoh.Galois

end AlgebraicGeometry
