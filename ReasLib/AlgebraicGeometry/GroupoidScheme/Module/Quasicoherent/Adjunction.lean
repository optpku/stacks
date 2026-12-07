module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Cartesian
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Forget
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Adjunctions for quasi-coherent modules on groupoid schemes

This module constructs pushforward of equivariant quasi-coherent modules along a qcqs
morphism with cartesian target square into a flat groupoid scheme. Its underlying functor
is ordinary quasi-coherent pushforward, and it is right adjoint to equivariant pullback.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

variable {S : Scheme.{u}} {G H : GroupoidScheme S}

/-- The arrow map is quasi-compact by base change of the object map. -/
theorem arrow_quasiCompact (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] : QuasiCompact f.arrow.left :=
  MorphismProperty.of_isPullback hcart.flip inferInstance

/-- The arrow map is quasi-separated by base change of the object map. -/
theorem arrow_quasiSeparated (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiSeparated f.obj.left] : QuasiSeparated f.arrow.left :=
  MorphismProperty.of_isPullback hcart.flip inferInstance

/-- Ordinary pushforward on the arrow schemes, with qcqs inherited from the target square. -/
def arrowPushforward (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left] :
    Scheme.QCoh G.R.left ⥤ Scheme.QCoh H.R.left :=
  @Scheme.QCoh.pushforward _ _ f.arrow.left
    (arrow_quasiCompact f hcart) (arrow_quasiSeparated f hcart)

/-- The canonical base-change map for the target square. Only its forward map is needed. -/
def targetBaseChangeHom (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    (F : Scheme.QCoh G.U.left) :
    (Scheme.QCoh.pullback H.t.left).obj ((Scheme.QCoh.pushforward f.obj.left).obj F) ⟶
      (arrowPushforward f hcart).obj ((Scheme.QCoh.pullback G.t.left).obj F) :=
  letI := arrow_quasiCompact f hcart
  letI := arrow_quasiSeparated f hcart
  (Scheme.QCoh.BaseChange.map hcart.flip.toCommSq).app F

/-- The canonical base-change map for the source square. -/
def sourceBaseChangeHom (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    (F : Scheme.QCoh G.U.left) :
    (Scheme.QCoh.pullback H.s.left).obj ((Scheme.QCoh.pushforward f.obj.left).obj F) ⟶
      (arrowPushforward f hcart).obj ((Scheme.QCoh.pullback G.s.left).obj F) :=
  letI := arrow_quasiCompact f hcart
  letI := arrow_quasiSeparated f hcart
  (Scheme.QCoh.BaseChange.map ⟨map_s_left f⟩).app F

/-- Flat base change for the source square. Cartesianity follows from the target square
by groupoid inversion (`Hom.sourceSquare_isPullback`). The inverse used below is the unique
inverse of this specified canonical map, not a separately supplied isomorphism. -/
theorem sourceBaseChangeHom_isIso (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    [Flat H.s.left] [Flat H.t.left] (F : Scheme.QCoh G.U.left) :
    IsIso (sourceBaseChangeHom f hcart F) := by
  letI := arrow_quasiCompact f hcart
  letI := arrow_quasiSeparated f hcart
  change IsIso ((Scheme.QCoh.BaseChange.map
    (Hom.sourceSquare_isPullback f hcart).flip.toCommSq).app F)
  letI : IsIso (Scheme.QCoh.BaseChange.map
      (Hom.sourceSquare_isPullback f hcart).flip.toCommSq) :=
    Scheme.QCoh.BaseChange.map_isIso (Hom.sourceSquare_isPullback f hcart).flip
  infer_instance

section Pushforward

variable (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    [Flat H.s.left] [Flat H.t.left]

/-- Transport the pushed-forward action across the two canonical base-change maps. -/
def pushforwardAction (A : G.QCoh) :
    (Scheme.QCoh.pullback H.t.left).obj
        ((Scheme.QCoh.pushforward f.obj.left).obj A.obj) ⟶
      (Scheme.QCoh.pullback H.s.left).obj
        ((Scheme.QCoh.pushforward f.obj.left).obj A.obj) :=
  targetBaseChangeHom f hcart A.obj ≫
    (arrowPushforward f hcart).map A.action ≫
      (@asIso _ _ _ _ (sourceBaseChangeHom f hcart A.obj)
        (sourceBaseChangeHom_isIso f hcart A.obj)).inv

/-- Flat base change transports the cocycle law to the pushed-forward action. -/
theorem pushforwardAction_cocycle (A : G.QCoh) :
    Cocycle H ((Scheme.QCoh.pushforward f.obj.left).obj A.obj)
      (pushforwardAction f hcart A) := sorry

/-- Flat base change transports the unit law to the pushed-forward action. -/
theorem pushforwardAction_unit (A : G.QCoh) :
    Unit H ((Scheme.QCoh.pushforward f.obj.left).obj A.obj)
      (pushforwardAction f hcart A) := sorry

/-- Pushforward of an equivariant module, with underlying module exactly ordinary pushforward. -/
def pushforwardObj (A : G.QCoh) : H.QCoh :=
  of ((Scheme.QCoh.pushforward f.obj.left).obj A.obj) (pushforwardAction f hcart A)
    (pushforwardAction_cocycle f hcart A) (pushforwardAction_unit f hcart A)

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward of an underlying map respects the transported actions. -/
theorem pushforwardMap_compatibility {A B : G.QCoh} (a : A ⟶ B) :
    (Scheme.QCoh.pullback H.t.left).map
        ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) ≫
        (pushforwardObj f hcart B).action =
      (pushforwardObj f hcart A).action ≫
        (Scheme.QCoh.pullback H.s.left).map
          ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) := by
  letI := arrow_quasiCompact f hcart
  letI := arrow_quasiSeparated f hcart
  letI := sourceBaseChangeHom_isIso f hcart A.obj
  letI := sourceBaseChangeHom_isIso f hcart B.obj
  have ht :
      (Scheme.QCoh.pullback H.t.left).map
          ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) ≫
          targetBaseChangeHom f hcart B.obj =
        targetBaseChangeHom f hcart A.obj ≫
          (arrowPushforward f hcart).map ((Scheme.QCoh.pullback G.t.left).map (hom a)) :=
    (Scheme.QCoh.BaseChange.map hcart.flip.toCommSq).naturality (hom a)
  have hs :
      (Scheme.QCoh.pullback H.s.left).map
          ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) ≫
          sourceBaseChangeHom f hcart B.obj =
        sourceBaseChangeHom f hcart A.obj ≫
          (arrowPushforward f hcart).map ((Scheme.QCoh.pullback G.s.left).map (hom a)) :=
    (Scheme.QCoh.BaseChange.map
      (Hom.sourceSquare_isPullback f hcart).flip.toCommSq).naturality (hom a)
  have hs' :
      (arrowPushforward f hcart).map ((Scheme.QCoh.pullback G.s.left).map (hom a)) ≫
          inv (sourceBaseChangeHom f hcart B.obj) =
        inv (sourceBaseChangeHom f hcart A.obj) ≫
          (Scheme.QCoh.pullback H.s.left).map
            ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) := by
    apply (cancel_mono (sourceBaseChangeHom f hcart B.obj)).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hs]
    simp only [IsIso.inv_hom_id_assoc]
  have ha : (Scheme.QCoh.pullback G.t.left).map (hom a) ≫ B.action =
      A.action ≫ (Scheme.QCoh.pullback G.s.left).map (hom a) :=
    (a : System.Hom A B).compatibility
  change (Scheme.QCoh.pullback H.t.left).map
        ((Scheme.QCoh.pushforward f.obj.left).map (hom a)) ≫ pushforwardAction f hcart B =
      pushforwardAction f hcart A ≫ (Scheme.QCoh.pullback H.s.left).map
        ((Scheme.QCoh.pushforward f.obj.left).map (hom a))
  dsimp only [pushforwardAction]
  simp only [asIso_inv]
  calc
    _ = targetBaseChangeHom f hcart A.obj ≫
        (arrowPushforward f hcart).map
          ((Scheme.QCoh.pullback G.t.left).map (hom a) ≫ B.action) ≫
        inv (sourceBaseChangeHom f hcart B.obj) := by
      simp only [Functor.map_comp, ← Category.assoc]
      rw [ht]
    _ = targetBaseChangeHom f hcart A.obj ≫
        (arrowPushforward f hcart).map
          (A.action ≫ (Scheme.QCoh.pullback G.s.left).map (hom a)) ≫
        inv (sourceBaseChangeHom f hcart B.obj) := by rw [ha]
    _ = _ := by
      simp only [Functor.map_comp, Category.assoc]
      rw [hs']

/-- Equivariant pushforward on morphisms is ordinary pushforward on underlying morphisms. -/
def pushforwardMap {A B : G.QCoh} (a : A ⟶ B) :
    pushforwardObj f hcart A ⟶ pushforwardObj f hcart B :=
  System.Hom.of ((Scheme.QCoh.pushforward f.obj.left).map (hom a))
    (pushforwardMap_compatibility f hcart a)

/-- Pushforward of equivariant quasi-coherent modules. -/
def pushforward : G.QCoh ⥤ H.QCoh where
  obj := pushforwardObj f hcart
  map := pushforwardMap f hcart
  map_id A := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pushforward f.obj.left).map_id A.obj
  map_comp a b := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pushforward f.obj.left).map_comp (hom a) (hom b)

/-- The underlying module of equivariant pushforward is ordinary pushforward. -/
theorem pushforward_obj (A : G.QCoh) :
    ((pushforward f hcart).obj A).obj =
      (Scheme.QCoh.pushforward f.obj.left).obj A.obj := rfl

/-- The action of equivariant pushforward is the explicit base-change transport. -/
theorem pushforward_action (A : G.QCoh) :
    ((pushforward f hcart).obj A).action = pushforwardAction f hcart A := rfl

/-- Pushforward on underlying morphisms computes as ordinary pushforward. -/
theorem pushforward_map {A B : G.QCoh} (a : A ⟶ B) :
    hom ((pushforward f hcart).map a) =
      (Scheme.QCoh.pushforward f.obj.left).map (hom a) := rfl

/-- Forgetting the action after pushforward recovers ordinary pushforward as a functor. -/
theorem pushforward_forget :
    pushforward f hcart ⋙ forget H = forget G ⋙ Scheme.QCoh.pushforward f.obj.left := rfl

/-- The ordinary adjunction unit is equivariant for the transported action. -/
theorem adjunctionUnit_compatibility (A : H.QCoh) :
    (Scheme.QCoh.pullback H.t.left).map
        ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.app A.obj) ≫
        ((pushforward f hcart).obj ((pullback f).obj A)).action =
      A.action ≫ (Scheme.QCoh.pullback H.s.left).map
        ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.app A.obj) := sorry

/-- The equivariant unit is the ordinary unit on underlying modules. -/
def adjunctionUnitApp (A : H.QCoh) :
    A ⟶ (pushforward f hcart).obj ((pullback f).obj A) :=
  System.Hom.of ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.app A.obj)
    (adjunctionUnit_compatibility f hcart A)

/-- Underlying-map computation for the equivariant unit. -/
theorem adjunctionUnitApp_hom (A : H.QCoh) :
    hom (adjunctionUnitApp f hcart A) =
      (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.app A.obj := rfl

/-- The equivariant unit natural transformation. -/
def adjunctionUnit : 𝟭 H.QCoh ⟶ pullback f ⋙ pushforward f hcart where
  app := adjunctionUnitApp f hcart
  naturality A B a := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.naturality (hom a)

/-- The ordinary adjunction counit is equivariant for the transported action. -/
theorem adjunctionCounit_compatibility (A : G.QCoh) :
    (Scheme.QCoh.pullback G.t.left).map
        ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.app A.obj) ≫
        A.action =
      ((pullback f).obj ((pushforward f hcart).obj A)).action ≫
        (Scheme.QCoh.pullback G.s.left).map
          ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.app A.obj) := sorry

/-- The equivariant counit is the ordinary counit on underlying modules. -/
def adjunctionCounitApp (A : G.QCoh) :
    (pullback f).obj ((pushforward f hcart).obj A) ⟶ A :=
  System.Hom.of ((Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.app A.obj)
    (adjunctionCounit_compatibility f hcart A)

/-- Underlying-map computation for the equivariant counit. -/
theorem adjunctionCounitApp_hom (A : G.QCoh) :
    hom (adjunctionCounitApp f hcart A) =
      (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.app A.obj := rfl

/-- The equivariant counit natural transformation. -/
def adjunctionCounit : pushforward f hcart ⋙ pullback f ⟶ 𝟭 G.QCoh where
  app := adjunctionCounitApp f hcart
  naturality A B a := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.naturality (hom a)

/-- Equivariant pullback is left adjoint to the explicit equivariant pushforward. -/
def pullbackPushforwardAdjunctionOfTargetSquare : pullback f ⊣ pushforward f hcart where
  unit := adjunctionUnit f hcart
  counit := adjunctionCounit f hcart
  left_triangle_components A := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).left_triangle_components A.obj
  right_triangle_components A := by
    apply System.Hom.ext
    exact (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).right_triangle_components A.obj

/-- The adjunction unit computes as the ordinary adjunction unit on modules. -/
theorem pullbackPushforwardAdjunction_unit_hom (A : H.QCoh) :
    hom ((pullbackPushforwardAdjunctionOfTargetSquare f hcart).unit.app A) =
      (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).unit.app A.obj := rfl

/-- The adjunction counit computes as the ordinary adjunction counit on modules. -/
theorem pullbackPushforwardAdjunction_counit_hom (A : G.QCoh) :
    hom ((pullbackPushforwardAdjunctionOfTargetSquare f hcart).counit.app A) =
      (Scheme.QCoh.pullbackPushforwardAdjunction f.obj.left).counit.app A.obj := rfl

end Pushforward

/-- If the target square is a pullback, equivariant pullback along a qcqs morphism into a flat
groupoid scheme is a left adjoint. -/
theorem pullbackOfTargetSquareIsLeftAdjoint (f : Hom G H)
    (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    [Flat H.s.left] [Flat H.t.left] :
    (pullback f).IsLeftAdjoint :=
  ⟨_, ⟨pullbackPushforwardAdjunctionOfTargetSquare f hcart⟩⟩

/-- Equivariant pullback along a cartesian qcqs morphism into a flat groupoid scheme is a left
adjoint. -/
theorem pullbackOfIsCartesianIsLeftAdjoint (f : Hom G H) (hf : f.IsCartesian)
    [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
    [Flat H.s.left] [Flat H.t.left] :
    (pullback f).IsLeftAdjoint := by
  simpa using
    (pullbackOfTargetSquareIsLeftAdjoint f (Hom.targetSquare_isPullback f hf))

end AlgebraicGeometry.GroupoidScheme.QCoh
