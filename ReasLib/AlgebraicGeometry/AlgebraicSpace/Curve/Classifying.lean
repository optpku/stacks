module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.FamilyOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StackInSets.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian

/-!
# Classification of families of curves

Pullback along scheme-valued points defines the absolute and relative classifying functors
for families of curves over an algebraic space.
-/

@[expose] public section

-- Local declaration justification (metaprogramming implementation): exposed data definitions
-- must reference their private construction and projection laws under Lean's module visibility rules.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/-- Cartesian functors from the stack of points of an algebraic space to the stack of curves. -/
abbrev Mor {S : Scheme.{u}} (T : AlgebraicSpace S) :=
  CartesianBasedFunctor (stackInSets T).p (p S)

/-- A morphism into the stack of curves commutes strictly with the base projections. -/
theorem mor_w {S : Scheme.{u}} {T : AlgebraicSpace S} (F : Mor T) :
    F.toFunctor ⋙ p S = (stackInSets T).p := F.toBasedFunctor.w

private theorem classifying_hom_ext {S : Scheme.{u}} {P Q : Obj S}
    {f g : P ⟶ Q} (hl : spaceMap f = spaceMap g) (hr : baseMap f = baseMap g) : f = g := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  exact CommaMorphism.ext hl hr

@[simp] private theorem classifying_spaceMap_id {S : Scheme.{u}} (P : Obj S) :
    spaceMap (𝟙 P) = 𝟙 (space P) := rfl

@[simp] private theorem classifying_spaceMap_comp {S : Scheme.{u}} {P Q R : Obj S}
    (f : P ⟶ Q) (g : Q ⟶ R) : spaceMap (f ≫ g) = spaceMap f ≫ spaceMap g := rfl

@[simp] private theorem classifying_baseMap_id {S : Scheme.{u}} (P : Obj S) :
    baseMap (𝟙 P) = 𝟙 (base P) := rfl

@[simp] private theorem classifying_baseMap_comp {S : Scheme.{u}} {P Q R : Obj S}
    (f : P ⟶ Q) (g : Q ⟶ R) : baseMap (f ≫ g) = baseMap f ≫ baseMap g := rfl

@[simp] private theorem classifying_pointMap_id {S : Scheme.{u}} {T : AlgebraicSpace S}
    (x : (stackInSets T).total) : stackInSets.pointMap (𝟙 x) = 𝟙 _ := rfl

@[simp] private theorem classifying_pointMap_comp {S : Scheme.{u}} {T : AlgebraicSpace S}
    {x y z : (stackInSets T).total} (f : x ⟶ y) (g : y ⟶ z) :
    stackInSets.pointMap (f ≫ g) = stackInSets.pointMap f ≫ stackInSets.pointMap g := rfl

@[simp] private theorem classifying_ofOverMap_id {S : Scheme.{u}} (U : Over S) :
    ofOverMap (𝟙 U) = 𝟙 (ofOver U) := (ofOverFunctor S).map_id U

@[simp] private theorem classifying_ofOverMap_comp {S : Scheme.{u}} {U V W : Over S}
    (f : U ⟶ V) (g : V ⟶ W) :
    ofOverMap (f ≫ g) = ofOverMap f ≫ ofOverMap g := (ofOverFunctor S).map_comp f g

private def classifyingPoint {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) (x : (stackInSets T).total) : Obj S :=
  mk (pullback.snd (FamilyOver.hom P) (stackInSets.pointHom x))

private def classifyingPointMap {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) {x y : (stackInSets T).total} (f : x ⟶ y) :
    space (classifyingPoint P x) ⟶ space (classifyingPoint P y) :=
  pullback.map (FamilyOver.hom P) (stackInSets.pointHom x)
    (FamilyOver.hom P) (stackInSets.pointHom y)
    (𝟙 _) ((ofOverFunctor S).map (stackInSets.pointMap f)) (𝟙 T)
    (by simp) (by simpa only [ofOverFunctor, Category.comp_id] using (stackInSets.pointHom_naturality f).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem classifyingToObj_square {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) {x y : (stackInSets T).total} (f : x ⟶ y) :
    (classifyingPointMap P f ≫ hom (classifyingPoint P y) =
      hom (classifyingPoint P x) ≫ (ofOverFunctor S).map (stackInSets.pointMap f)) ∧
    IsPullback (classifyingPointMap P f) (hom (classifyingPoint P x))
      (hom (classifyingPoint P y)) ((ofOverFunctor S).map (stackInSets.pointMap f)) := by
  have hw : classifyingPointMap P f ≫ hom (classifyingPoint P y) =
      hom (classifyingPoint P x) ≫ (ofOverFunctor S).map (stackInSets.pointMap f) := by
    simp [classifyingPointMap, classifyingPoint, mk_hom, mk_base, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp]
  refine ⟨hw, IsPullback.of_right ?_ hw
    (IsPullback.of_hasPullback (FamilyOver.hom P) (stackInSets.pointHom y))⟩
  simpa only [classifyingPointMap, classifyingPoint, mk_hom, mk_base, pullback.map, pullback.lift_fst, pullback.lift_snd,
    Category.id_comp, Category.comp_id, stackInSets.pointHom_naturality] using
    (IsPullback.of_hasPullback (FamilyOver.hom P) (stackInSets.pointHom x))

private def classifyingPointHom {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) {x y : (stackInSets T).total} (f : x ⟶ y) :
    classifyingPoint P x ⟶ classifyingPoint P y :=
  homMk (classifyingPointMap P f) (stackInSets.pointMap f)
    (classifyingToObj_square P f).1 (classifyingToObj_square P f).2

set_option backward.isDefEq.respectTransparency false in
private theorem classifyingToObj_laws {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) :
    (∀ x, classifyingPointHom P (𝟙 x) = 𝟙 (classifyingPoint P x)) ∧
    (∀ {x y z : (stackInSets T).total} (f : x ⟶ y) (g : y ⟶ z),
      classifyingPointHom P (f ≫ g) = classifyingPointHom P f ≫ classifyingPointHom P g) :=
  by
  constructor
  · intro x
    apply classifying_hom_ext
    · apply pullback.hom_ext <;> simp [classifyingPointHom, classifyingPointMap,
        classifyingPoint, homMk_left, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp]
    · rfl
  · intro x y z f g
    apply classifying_hom_ext
    · apply pullback.hom_ext <;> simp [classifyingPointHom, classifyingPointMap,
        classifyingPoint, homMk_left, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp, Category.assoc]
    · rfl

/-- Pullback of a fixed family along scheme-valued points, as a functor to curve families. -/
def classifyingToObj {S : Scheme.{u}} {T : AlgebraicSpace S} (P : FamilyOver T) :
    (stackInSets T).total ⥤ Obj S where
  obj := classifyingPoint P
  map := classifyingPointHom P
  map_id := (classifyingToObj_laws P).1
  map_comp := (classifyingToObj_laws P).2

/-- Evaluation of the pullback functor is the actual pullback family. -/
theorem classifyingToObj_obj {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) (x : (stackInSets T).total) :
    (classifyingToObj P).obj x =
      mk (pullback.snd (FamilyOver.hom P) (stackInSets.pointHom x)) := rfl

private theorem classifyingToObj_over {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) : classifyingToObj P ⋙ p S = (stackInSets T).p := by
  rfl

/-- The cartesian functor to curves determined by a family over an algebraic space. -/
def classifyingFunctor {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) : Mor T :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (classifyingToObj P) (classifyingToObj_over P))

/-- Forgetting the cartesian structure recovers the pullback functor. -/
theorem classifyingFunctor_toFunctor {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) :
    (classifyingFunctor P).toFunctor = classifyingToObj P := rfl

private def classifyingMapSpace {S : Scheme.{u}} {T : AlgebraicSpace S}
    {P Q : FamilyOver T} (φ : P ⟶ Q) (x : (stackInSets T).total) :
    space (classifyingPoint P x) ⟶ space (classifyingPoint Q x) :=
  pullback.map (FamilyOver.hom P) (stackInSets.pointHom x)
    (FamilyOver.hom Q) (stackInSets.pointHom x)
    (FamilyOver.spaceMap φ) (𝟙 _) (𝟙 T)
    (by simpa only [FamilyOver.hom, FamilyOver.spaceMap, Category.comp_id] using φ.iso.hom.hom.w.symm) (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem classifyingMap_square {S : Scheme.{u}} {T : AlgebraicSpace S}
    {P Q : FamilyOver T} (φ : P ⟶ Q) (x : (stackInSets T).total) :
    (classifyingMapSpace φ x ≫ hom (classifyingPoint Q x) =
      hom (classifyingPoint P x) ≫ (ofOverFunctor S).map (𝟙 (stackInSets.pointBase x))) ∧
    IsPullback (classifyingMapSpace φ x) (hom (classifyingPoint P x))
      (hom (classifyingPoint Q x)) ((ofOverFunctor S).map (𝟙 (stackInSets.pointBase x))) :=
  by
  have hw : classifyingMapSpace φ x ≫ hom (classifyingPoint Q x) =
      hom (classifyingPoint P x) ≫ (ofOverFunctor S).map (𝟙 (stackInSets.pointBase x)) := by
    simp [classifyingMapSpace, classifyingPoint, mk_hom, mk_base, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp]
  let e : FamilyOver.space P ≅ FamilyOver.space Q :=
    (Over.forget T).mapIso ((familyOver T).ι.mapIso φ.iso)
  haveI : IsIso (FamilyOver.spaceMap φ) := (by
    change IsIso e.hom
    infer_instance)
  have hφ : IsPullback (FamilyOver.spaceMap φ) (FamilyOver.hom P)
      (FamilyOver.hom Q) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by
      simpa [FamilyOver.spaceMap, FamilyOver.hom] using φ.iso.hom.hom.w⟩
  refine ⟨hw, IsPullback.of_right ?_ hw
    (IsPullback.of_hasPullback (FamilyOver.hom Q) (stackInSets.pointHom x))⟩
  simpa [classifyingMapSpace, classifyingPoint, mk_hom, mk_base, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp] using
    ((IsPullback.of_hasPullback (FamilyOver.hom P) (stackInSets.pointHom x)).paste_horiz hφ)

private def classifyingMapApp {S : Scheme.{u}} {T : AlgebraicSpace S}
    {P Q : FamilyOver T} (φ : P ⟶ Q) (x : (stackInSets T).total) :
    (classifyingToObj P).obj x ⟶ (classifyingToObj Q).obj x :=
  homMk (classifyingMapSpace φ x) (𝟙 (stackInSets.pointBase x))
    (classifyingMap_square φ x).1 (classifyingMap_square φ x).2

set_option backward.isDefEq.respectTransparency false in
private theorem classifyingMap_laws {S : Scheme.{u}} {T : AlgebraicSpace S}
    {P Q : FamilyOver T} (φ : P ⟶ Q) :
    (∀ {x y : (stackInSets T).total} (f : x ⟶ y),
      (classifyingToObj P).map f ≫ classifyingMapApp φ y =
        classifyingMapApp φ x ≫ (classifyingToObj Q).map f) ∧
    (∀ x, (p S).IsHomLift (𝟙 ((stackInSets T).p.obj x)) (classifyingMapApp φ x)) := by
  constructor
  · intro x y f
    apply classifying_hom_ext
    · apply pullback.hom_ext <;> simp [classifyingToObj, classifyingPointHom,
        classifyingPointMap, classifyingMapApp, classifyingMapSpace, classifyingPoint,
        homMk_left, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp, Category.assoc]
    · change stackInSets.pointMap f ≫ 𝟙 _ = 𝟙 _ ≫ stackInSets.pointMap f
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro x
    change (p S).IsHomLift ((p S).map (classifyingMapApp φ x)) (classifyingMapApp φ x)
    infer_instance

private def classifyingMap {S : Scheme.{u}} {T : AlgebraicSpace S}
    {P Q : FamilyOver T} (φ : P ⟶ Q) : classifyingFunctor P ⟶ classifyingFunctor Q :=
  CartesianBasedFunctor.homMk
    { app := classifyingMapApp φ
      naturality := fun {_ _} f ↦ (classifyingMap_laws φ).1 f
      isHomLift' := (classifyingMap_laws φ).2 }

set_option backward.isDefEq.respectTransparency false in
private theorem classifying_laws {S : Scheme.{u}} (T : AlgebraicSpace S) :
    (∀ P : FamilyOver T, classifyingMap (𝟙 P) = 𝟙 (classifyingFunctor P)) ∧
    (∀ {P Q R : FamilyOver T} (φ : P ⟶ Q) (ψ : Q ⟶ R),
      classifyingMap (φ ≫ ψ) = classifyingMap φ ≫ classifyingMap ψ) := by
  constructor
  · intro P
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change classifyingMapApp (𝟙 P) x = 𝟙 ((classifyingToObj P).obj x)
    apply classifying_hom_ext
    · apply pullback.hom_ext <;> simp [classifyingMap, classifyingMapApp,
        classifyingMapSpace, classifyingPoint, FamilyOver.spaceMap, homMk_left, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp] <;> exact Category.id_comp _
    · rfl
  · intro P Q R φ ψ
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change classifyingMapApp (φ ≫ ψ) x = classifyingMapApp φ x ≫ classifyingMapApp ψ x
    apply classifying_hom_ext
    · apply pullback.hom_ext <;> simp [classifyingMap, classifyingMapApp,
        classifyingMapSpace, classifyingPoint, FamilyOver.spaceMap, homMk_left, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, mk_space,
        Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp, Category.assoc]
    · change (𝟙 (stackInSets.pointBase x)) = 𝟙 _ ≫ 𝟙 _
      exact (Category.comp_id _).symm

/-- The functor classifying families of curves by their scheme-valued pullbacks. -/
def classifying {S : Scheme.{u}} (T : AlgebraicSpace S) : FamilyOver T ⥤ Mor T where
  obj := classifyingFunctor
  map := classifyingMap
  map_id := (classifying_laws T).1
  map_comp := (classifying_laws T).2

/-- Classification sends a family to its cartesian pullback functor. -/
theorem classifying_obj {S : Scheme.{u}} {T : AlgebraicSpace S} (P : FamilyOver T) :
    (classifying T).obj P = classifyingFunctor P := rfl

/-- Classification at a scheme-valued point is the actual pullback family. -/
theorem classifying_obj_point {S : Scheme.{u}} {T : AlgebraicSpace S}
    (P : FamilyOver T) (x : (stackInSets T).total) :
    ((classifying T).obj P).toFunctor.obj x =
      mk (pullback.snd (FamilyOver.hom P) (stackInSets.pointHom x)) := rfl

/-- Scheme-valued points of the domain of a base map, regarded as schemes over its codomain. -/
def pointOver {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    (stackInSets T).total ⥤ SchemeOver B where
  obj x := SchemeOver.mk (stackInSets.pointHom x ≫ b)
  map {x y} f := CostructuredArrow.homMk (stackInSets.pointMap f)
    (by change (ofOverFunctor S).map (stackInSets.pointMap f) ≫
          (stackInSets.pointHom y ≫ b) = stackInSets.pointHom x ≫ b
        rw [← Category.assoc, stackInSets.pointHom_naturality]
        rfl)
  map_id x := by apply CostructuredArrow.hom_ext; rfl
  map_comp f g := by apply CostructuredArrow.hom_ext; rfl

/-- Cartesian functors over schemes over the target of a base map into the relative curve stack. -/
abbrev MorOver {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :=
  CartesianBasedFunctor (pointOver b) (CostructuredArrow.pre (p S) (ofOverFunctor S) B)

private def classifyingOverPoint {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) (x : (stackInSets T).total) :
    CostructuredArrow (p S ⋙ ofOverFunctor S) B :=
  CostructuredArrow.mk (Y := (classifyingToObj P).obj x) (stackInSets.pointHom x ≫ b)

private def classifyingOverPointHom {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) {x y : (stackInSets T).total} (f : x ⟶ y) :
    classifyingOverPoint b P x ⟶ classifyingOverPoint b P y :=
  CostructuredArrow.homMk ((classifyingToObj P).map f)
    (by change (ofOverFunctor S).map (stackInSets.pointMap f) ≫
          (stackInSets.pointHom y ≫ b) = stackInSets.pointHom x ≫ b
        rw [← Category.assoc, stackInSets.pointHom_naturality]
        rfl)

private theorem classifyingOverToObj_laws {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) :
    (∀ x, classifyingOverPointHom b P (𝟙 x) = 𝟙 (classifyingOverPoint b P x)) ∧
    (∀ {x y z : (stackInSets T).total} (f : x ⟶ y) (g : y ⟶ z),
      classifyingOverPointHom b P (f ≫ g) =
        classifyingOverPointHom b P f ≫ classifyingOverPointHom b P g) := by
  constructor
  · intro x
    apply CostructuredArrow.hom_ext
    exact (classifyingToObj P).map_id x
  · intro x y z f g
    apply CostructuredArrow.hom_ext
    exact (classifyingToObj P).map_comp f g

private def classifyingOverToObj {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) :
    (stackInSets T).total ⥤ CostructuredArrow (p S ⋙ ofOverFunctor S) B where
  obj := classifyingOverPoint b P
  map := classifyingOverPointHom b P
  map_id := (classifyingOverToObj_laws b P).1
  map_comp := (classifyingOverToObj_laws b P).2

private theorem classifyingOverToObj_over {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) :
    classifyingOverToObj b P ⋙ CostructuredArrow.pre (p S) (ofOverFunctor S) B =
      pointOver b := by
  rfl

private def classifyingOverBased {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) :=
  BasedFunctor.ofFunctor (classifyingOverToObj b P) (classifyingOverToObj_over b P)

set_option backward.isDefEq.respectTransparency false in
private theorem classifyingOverFunctor_cartesian {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) :
    (classifyingOverBased b P).PreservesStronglyCartesian := by
  intro x y f _
  let q := CostructuredArrow.pre (p S) (ofOverFunctor S) B
  let α := (classifyingOverBased b P).map f
  change q.IsStronglyCartesian (q.map α) α
  haveI : (p S).IsStronglyCartesian ((p S).map α.left) α.left :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian (p S) _ _
  refine ⟨?_⟩
  intro a g β hβ
  have hb := congrArg (fun h => h.left)
    (IsHomLift.eq_of_isHomLift q (g ≫ q.map α) β)
  change g.left ≫ (p S).map α.left = (p S).map β.left at hb
  haveI : (p S).IsHomLift (g.left ≫ (p S).map α.left) β.left := by
    rw [hb]
    infer_instance
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
    Functor.IsStronglyCartesian.universal_property' (p := p S)
      (f := (p S).map α.left) (φ := α.left) g.left β.left
  have hleft := @IsHomLift.eq_of_isHomLift _ _ _ _ (p S)
    _ _ g.left χ hχ
  let γ : a ⟶ (classifyingOverBased b P).obj x :=
    CostructuredArrow.homMk χ (by
      change (ofOverFunctor S).map ((p S).map χ) ≫ _ = _
      rw [← hleft]
      exact g.w)
  have hγ : q.IsHomLift g γ := by
    have he : g = q.map γ := CostructuredArrow.hom_ext _ _ hleft
    rw [he]
    infer_instance
  refine ⟨γ, ⟨hγ, CostructuredArrow.hom_ext _ _ hfac⟩, ?_⟩
  rintro δ ⟨hδ, hδfac⟩
  apply CostructuredArrow.hom_ext
  apply huniq δ.left
  have hd := congrArg (fun h => h.left)
    (@IsHomLift.eq_of_isHomLift _ _ _ _ q _ _ g δ hδ)
  change g.left = (p S).map δ.left at hd
  refine ⟨?_, congrArg (fun h => h.left) hδfac⟩
  rw [hd]
  infer_instance

private def classifyingOverFunctor {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (P : FamilyOver T) : MorOver b :=
  CartesianBasedFunctor.ofBasedFunctor (classifyingOverBased b P)
    (classifyingOverFunctor_cartesian b P)

private def classifyingOverMapApp {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {P Q : FamilyOver T} (φ : P ⟶ Q) (x : (stackInSets T).total) :
    (classifyingOverToObj b P).obj x ⟶ (classifyingOverToObj b Q).obj x :=
  CostructuredArrow.homMk (classifyingMapApp φ x)
    (by change (ofOverFunctor S).map (𝟙 (stackInSets.pointBase x)) ≫
          (stackInSets.pointHom x ≫ b) = stackInSets.pointHom x ≫ b
        simp only [ofOverFunctor, CategoryTheory.Functor.map_id, Category.id_comp])

private theorem classifyingOverMap_laws {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {P Q : FamilyOver T} (φ : P ⟶ Q) :
    (∀ {x y : (stackInSets T).total} (f : x ⟶ y),
      (classifyingOverToObj b P).map f ≫ classifyingOverMapApp b φ y =
        classifyingOverMapApp b φ x ≫ (classifyingOverToObj b Q).map f) ∧
    (∀ x, (CostructuredArrow.pre (p S) (ofOverFunctor S) B).IsHomLift
      (𝟙 ((pointOver b).obj x)) (classifyingOverMapApp b φ x)) := by
  constructor
  · intro x y f
    apply CostructuredArrow.hom_ext
    exact (classifyingMap_laws φ).1 f
  · intro x
    change (CostructuredArrow.pre (p S) (ofOverFunctor S) B).IsHomLift
      ((CostructuredArrow.pre (p S) (ofOverFunctor S) B).map (classifyingOverMapApp b φ x))
      (classifyingOverMapApp b φ x)
    infer_instance

private def classifyingOverMap {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {P Q : FamilyOver T} (φ : P ⟶ Q) :
    classifyingOverFunctor b P ⟶ classifyingOverFunctor b Q :=
  CartesianBasedFunctor.homMk
    { app := classifyingOverMapApp b φ
      naturality := fun {_ _} f ↦ (classifyingOverMap_laws b φ).1 f
      isHomLift' := (classifyingOverMap_laws b φ).2 }

private theorem classifyingOver_laws {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) :
    (∀ P : FamilyOver T, classifyingOverMap b (𝟙 P) = 𝟙 (classifyingOverFunctor b P)) ∧
    (∀ {P Q R : FamilyOver T} (φ : P ⟶ Q) (ψ : Q ⟶ R),
      classifyingOverMap b (φ ≫ ψ) = classifyingOverMap b φ ≫ classifyingOverMap b ψ) := by
  constructor
  · intro P
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    apply CostructuredArrow.hom_ext
    exact congrArg (fun η => η.hom.toNatTrans.app x) ((classifying_laws T).1 P)
  · intro P Q R φ ψ
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    apply CostructuredArrow.hom_ext
    exact congrArg (fun η => η.hom.toNatTrans.app x) ((classifying_laws T).2 φ ψ)

/-- The relative classifying functor carries pullback families and their structural maps to the base. -/
def classifyingOver {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    FamilyOver T ⥤ MorOver b where
  obj := classifyingOverFunctor b
  map := classifyingOverMap b
  map_id := (classifyingOver_laws b).1
  map_comp := (classifyingOver_laws b).2

private def forgetBaseToObj {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (F : MorOver b) : (stackInSets T).total ⥤ Obj S :=
  F.toFunctor ⋙ CostructuredArrow.proj (p S ⋙ ofOverFunctor S) B

private theorem forgetBaseFunctor_over {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (F : MorOver b) :
    forgetBaseToObj b F ⋙ p S = (stackInSets T).p := by
  have h := congrArg (fun H => H ⋙ CostructuredArrow.proj (ofOverFunctor S) B)
    F.toBasedFunctor.w
  exact h

private def forgetBaseBased {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (F : MorOver b) :=
  BasedFunctor.ofFunctor (forgetBaseToObj b F) (forgetBaseFunctor_over b F)

private theorem forgetBaseFunctor_cartesian {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (F : MorOver b) :
    (forgetBaseBased b F).PreservesStronglyCartesian := by
  exact BasedFunctor.PreservesStronglyCartesian.ofTargetInGroupoids _

private def forgetBaseFunctor {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) (F : MorOver b) : Mor T :=
  CartesianBasedFunctor.ofBasedFunctor (forgetBaseBased b F)
    (forgetBaseFunctor_cartesian b F)

private def forgetBaseNatTrans {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {F G : MorOver b} (η : F ⟶ G) :
    forgetBaseToObj b F ⟶ forgetBaseToObj b G :=
  Functor.whiskerRight η.hom.toNatTrans (CostructuredArrow.proj (p S ⋙ ofOverFunctor S) B)

private theorem forgetBaseMap_laws {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {F G : MorOver b} (η : F ⟶ G) :
    ∀ x, (p S).IsHomLift (𝟙 ((stackInSets T).p.obj x))
      ((forgetBaseNatTrans b η).app x) := by
  intro x
  let q := CostructuredArrow.pre (p S) (ofOverFunctor S) B
  let α := η.hom.toNatTrans.app x
  haveI : q.IsHomLift (𝟙 ((pointOver b).obj x)) α := η.hom.isHomLift' x
  have hd := IsHomLift.domain_eq q (𝟙 ((pointOver b).obj x)) α
  have hc := IsHomLift.codomain_eq q (𝟙 ((pointOver b).obj x)) α
  apply IsHomLift.of_fac' _ _ _
    (congrArg (fun X => X.left) hd) (congrArg (fun X => X.left) hc)
  have h := congrArg (fun f => f.left)
    (IsHomLift.fac' q (𝟙 ((pointOver b).obj x)) α)
  simp only [CostructuredArrow.comp_left, CostructuredArrow.id_left,
    CostructuredArrow.eqToHom_left] at h
  exact h

private def forgetBaseMap {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) {F G : MorOver b} (η : F ⟶ G) :
    forgetBaseFunctor b F ⟶ forgetBaseFunctor b G :=
  CartesianBasedFunctor.homMk
    { toNatTrans := forgetBaseNatTrans b η
      isHomLift' := forgetBaseMap_laws b η }

private theorem forgetBase_laws {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    (∀ F : MorOver b, forgetBaseMap b (𝟙 F) = 𝟙 (forgetBaseFunctor b F)) ∧
    (∀ {F G H : MorOver b} (η : F ⟶ G) (θ : G ⟶ H),
      forgetBaseMap b (η ≫ θ) = forgetBaseMap b η ≫ forgetBaseMap b θ) := by
  constructor
  · intro F
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    rfl
  · intro F G H η θ
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    rfl

/-- Forget the structural map to the relative base in a morphism to the relative curve stack. -/
def forgetBase {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) : MorOver b ⥤ Mor T where
  obj := forgetBaseFunctor b
  map := forgetBaseMap b
  map_id := (forgetBase_laws b).1
  map_comp := (forgetBase_laws b).2

/-- Forgetting the relative base from the relative classifier recovers absolute classification. -/
theorem classifyingOver_forgetBase {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    classifyingOver b ⋙ forgetBase b = classifying T := by
  rfl

/-- Pullback classification identifies families with absolute morphisms to the stack of curves. -/
instance classifying.instIsEquivalence {S : Scheme.{u}} (T : AlgebraicSpace S) :
    (classifying T).IsEquivalence := sorry

/-- Relative and absolute morphisms to the stack of curves form equivalent categories. -/
instance forgetBase.instIsEquivalence {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    (forgetBase b).IsEquivalence := sorry

/-- Pullback classification identifies families with relative morphisms to the stack of curves. -/
instance classifyingOver.instIsEquivalence {S : Scheme.{u}} {T B : AlgebraicSpace S}
    (b : T ⟶ B) : (classifyingOver b).IsEquivalence := by
  haveI : (classifyingOver b ⋙ forgetBase b).IsEquivalence := by
    rw [classifyingOver_forgetBase]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (classifyingOver b) (forgetBase b)

/-- For any base map, relative morphisms, absolute morphisms, and families of curves are
identified by the canonical comparison and classification functors. -/
theorem classifying_equivalences {S : Scheme.{u}} {T B : AlgebraicSpace S} (b : T ⟶ B) :
    (forgetBase b).IsEquivalence ∧ (classifying T).IsEquivalence ∧
      (classifyingOver b).IsEquivalence :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
