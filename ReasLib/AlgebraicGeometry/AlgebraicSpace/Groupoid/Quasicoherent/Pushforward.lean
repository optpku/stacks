module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Cartesian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Pushforward of quasi-coherent modules on groupoids in algebraic spaces

Along a quasi-compact quasi-separated morphism of groupoids whose target square is cartesian
and whose target source and target maps are flat, equivariant quasi-coherent modules push
forward by `(F, α) ↦ (f_* F, f_* α)` on equivariant quasi-coherent modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace QCoh

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {G H : GroupoidAlgebraicSpace B}

/-- Pushforward along the arrow component of a groupoid morphism with cartesian target square
preserves quasi-coherence. -/
theorem arrow_isQuasicoherent (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.R.left) :
    AlgebraicSpace.quasiCoherentModuleProperty H.R.left
      ((AlgebraicSpace.Modules.pushforward f.arrow.left).obj F.obj) :=
  by
  letI := Hom.arrow_quasiCompact f h_target
  letI := Hom.arrow_quasiSeparated f h_target
  exact AlgebraicSpace.QCoh.pushforward.mapsTo f.arrow.left F.obj F.property

/-- Quasi-coherent packaging of module pushforward along the arrow component. -/
def arrowPushforwardObj (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.R.left) : AlgebraicSpace.QCoh H.R.left :=
  ⟨(AlgebraicSpace.Modules.pushforward f.arrow.left).obj F.obj,
    arrow_isQuasicoherent f h_target F⟩

/-- Pushforward of a morphism along the arrow component, packaged on quasi-coherent modules. -/
def arrowPushforwardMap (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    {M N : AlgebraicSpace.QCoh G.R.left} (a : M ⟶ N) :
    arrowPushforwardObj f h_target M ⟶ arrowPushforwardObj f h_target N :=
  (AlgebraicSpace.quasiCoherentModuleProperty H.R.left).homMk
    ((AlgebraicSpace.Modules.pushforward f.arrow.left).map a.hom)

/-- The underived base-change 2-cell `(t')^* f_* ⟶ f_* t^*` along the flipped target square. -/
def targetBaseChangeNatTrans (f : Hom G H)
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) :
    AlgebraicSpace.Modules.pushforward f.obj.left ⋙
        AlgebraicSpace.Modules.pullback H.t.left ⟶
      AlgebraicSpace.Modules.pullback G.t.left ⋙
        AlgebraicSpace.Modules.pushforward f.arrow.left :=
  AlgebraicSpace.Modules.baseChange h_target.flip.w

/-- The underived mate component `(t')^* f_* F ⟶ f_* t^* F`. -/
def targetBaseChangeHom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    ((AlgebraicSpace.QCoh.pullback H.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj F)).obj ⟶
      (arrowPushforwardObj f h_target ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)).obj :=
  (targetBaseChangeNatTrans f h_target).app F.obj

/-- The underived base-change component along the target square is an isomorphism on
quasi-coherent modules. -/
theorem isIso_targetBaseChangeHom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    IsIso (targetBaseChangeHom f h_target F) :=
  sorry

/-- The identification `(t')^* f_* F ≅ f_* t^* F` obtained from the cartesian target square. -/
def targetBaseChangeIso (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback H.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj F) ≅
      arrowPushforwardObj f h_target ((AlgebraicSpace.QCoh.pullback G.t.left).obj F) :=
  (AlgebraicSpace.quasiCoherentModuleProperty H.R.left).isoMk
    (@asIso _ _ _ _ (targetBaseChangeHom f h_target F)
      (isIso_targetBaseChangeHom f h_target F))

/-- The forward component of `targetBaseChangeIso` is the mate of the flipped target square. -/
theorem targetBaseChangeIso_hom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    (targetBaseChangeIso f h_target F).hom.hom =
      (targetBaseChangeNatTrans f h_target).app F.obj :=
  by
  rfl

/-- The underived base-change 2-cell `(s')^* f_* ⟶ f_* s^*` along the source square. -/
def sourceBaseChangeNatTrans (f : Hom G H) :
    AlgebraicSpace.Modules.pushforward f.obj.left ⋙
        AlgebraicSpace.Modules.pullback H.s.left ⟶
      AlgebraicSpace.Modules.pullback G.s.left ⋙
        AlgebraicSpace.Modules.pushforward f.arrow.left :=
  AlgebraicSpace.Modules.baseChange (map_s_left f)

/-- The underived mate component `(s')^* f_* F ⟶ f_* s^* F`. -/
def sourceBaseChangeHom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    ((AlgebraicSpace.QCoh.pullback H.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj F)).obj ⟶
      (arrowPushforwardObj f h_target ((AlgebraicSpace.QCoh.pullback G.s.left).obj F)).obj :=
  (sourceBaseChangeNatTrans f).app F.obj

/-- The underived base-change component along the source square is an isomorphism on
quasi-coherent modules; cartesianness of the source square is used only here. -/
theorem isIso_sourceBaseChangeHom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    IsIso (sourceBaseChangeHom f h_target F) :=
  sorry

/-- The identification `(s')^* f_* F ≅ f_* s^* F` obtained from the source square. -/
def sourceBaseChangeIso (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback H.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj F) ≅
      arrowPushforwardObj f h_target ((AlgebraicSpace.QCoh.pullback G.s.left).obj F) :=
  (AlgebraicSpace.quasiCoherentModuleProperty H.R.left).isoMk
    (@asIso _ _ _ _ (sourceBaseChangeHom f h_target F)
      (isIso_sourceBaseChangeHom f h_target F))

/-- The forward component of `sourceBaseChangeIso` is the source-square mate. -/
theorem sourceBaseChangeIso_hom (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    (F : AlgebraicSpace.QCoh G.U.left) :
    (sourceBaseChangeIso f h_target F).hom.hom = (sourceBaseChangeNatTrans f).app F.obj :=
  by
  rfl

/-- The pushed-forward equivariance map `f_* α`, transported across the source and target
base-change identifications. -/
def pushforwardAction (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    (AlgebraicSpace.QCoh.pullback H.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj) ⟶
      (AlgebraicSpace.QCoh.pullback H.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj) :=
  (targetBaseChangeIso f h_target A.obj).hom ≫
    arrowPushforwardMap f h_target A.action ≫
      (sourceBaseChangeIso f h_target A.obj).inv

/-- The pushed-forward equivariance map satisfies the cocycle law. -/
theorem pushforwardAction_cocycle (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    Cocycle H ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj)
      (pushforwardAction f h_target A) :=
  sorry

/-- The pushed-forward equivariance map satisfies the unit law. -/
theorem pushforwardAction_unit (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    Unit H ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj)
      (pushforwardAction f h_target A) :=
  sorry

/-- Pushforward of an equivariant quasi-coherent module along a morphism of groupoids. -/
def pushforwardObj (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) : H.QCoh :=
  of ((AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj) (pushforwardAction f h_target A)
    (pushforwardAction_cocycle f h_target A) (pushforwardAction_unit f h_target A)

private theorem pushforwardActionCompatibility
    {C : Type*} [Category* C]
    {TM TN SM SN RM RN QM QN : C}
    (t : TM ⟶ TN) (s : SM ⟶ SN) (r : RM ⟶ RN) (q : QM ⟶ QN)
    (eM : TM ≅ RM) (eN : TN ≅ RN) (dM : SM ≅ QM) (dN : SN ≅ QN)
    (m : RM ⟶ QM) (n : RN ⟶ QN)
    (ht : t ≫ eN.hom = eM.hom ≫ r)
    (hs : s ≫ dN.hom = dM.hom ≫ q) (ha : r ≫ n = m ≫ q) :
    t ≫ (eN.hom ≫ n ≫ dN.inv) = (eM.hom ≫ m ≫ dM.inv) ≫ s := by
  apply (cancel_mono dN.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hs]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc t, ht, Category.assoc, ha]

/-- Pushforward of an underlying equivariant morphism remains compatible with equivariance. -/
theorem pushforwardMap_compatibility (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    {M N : G.QCoh} (a : M ⟶ N) :
    (AlgebraicSpace.QCoh.pullback H.t.left).map
          ((AlgebraicSpace.QCoh.pushforward f.obj.left).map (hom a)) ≫
        (pushforwardObj f h_target N).action =
      (pushforwardObj f h_target M).action ≫
        (AlgebraicSpace.QCoh.pullback H.s.left).map
          ((AlgebraicSpace.QCoh.pushforward f.obj.left).map (hom a)) :=
  by
  apply ObjectProperty.hom_ext
  apply pushforwardActionCompatibility
    (AlgebraicSpace.Modules.pullback H.t.left |>.map
      ((AlgebraicSpace.Modules.pushforward f.obj.left).map (hom a).hom))
    (AlgebraicSpace.Modules.pullback H.s.left |>.map
      ((AlgebraicSpace.Modules.pushforward f.obj.left).map (hom a).hom))
    ((AlgebraicSpace.Modules.pushforward f.arrow.left).map
      ((AlgebraicSpace.Modules.pullback G.t.left).map (hom a).hom))
    ((AlgebraicSpace.Modules.pushforward f.arrow.left).map
      ((AlgebraicSpace.Modules.pullback G.s.left).map (hom a).hom))
    (@asIso _ _ _ _ (targetBaseChangeHom f h_target M.obj)
      (isIso_targetBaseChangeHom f h_target M.obj))
    (@asIso _ _ _ _ (targetBaseChangeHom f h_target N.obj)
      (isIso_targetBaseChangeHom f h_target N.obj))
    (@asIso _ _ _ _ (sourceBaseChangeHom f h_target M.obj)
      (isIso_sourceBaseChangeHom f h_target M.obj))
    (@asIso _ _ _ _ (sourceBaseChangeHom f h_target N.obj)
      (isIso_sourceBaseChangeHom f h_target N.obj))
    ((AlgebraicSpace.Modules.pushforward f.arrow.left).map M.action.hom)
    ((AlgebraicSpace.Modules.pushforward f.arrow.left).map N.action.hom)
  · exact (targetBaseChangeNatTrans f h_target).naturality (hom a).hom
  · exact (sourceBaseChangeNatTrans f).naturality (hom a).hom
  · have h := congrArg (fun k ↦ k.hom) a.compatibility
    change (AlgebraicSpace.Modules.pullback G.t.left).map (hom a).hom ≫ N.action.hom =
      M.action.hom ≫ (AlgebraicSpace.Modules.pullback G.s.left).map (hom a).hom at h
    exact ((AlgebraicSpace.Modules.pushforward f.arrow.left).map_comp _ _).symm.trans
      ((congrArg (AlgebraicSpace.Modules.pushforward f.arrow.left).map h).trans
        ((AlgebraicSpace.Modules.pushforward f.arrow.left).map_comp _ _))

/-- Pushforward of a morphism of equivariant quasi-coherent modules. -/
def pushforwardMap (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    {M N : G.QCoh} (a : M ⟶ N) : pushforwardObj f h_target M ⟶ pushforwardObj f h_target N :=
  System.Hom.of ((AlgebraicSpace.QCoh.pushforward f.obj.left).map (hom a))
    (pushforwardMap_compatibility f h_target a)

/-- Pushforward preserves identity equivariant morphisms. -/
theorem pushforwardMap_id (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    pushforwardMap f h_target (𝟙 A) = 𝟙 (pushforwardObj f h_target A) :=
  by
  change System.Hom.mk _ _ = System.Hom.mk _ _
  congr 1
  exact (AlgebraicSpace.QCoh.pushforward f.obj.left).map_id A.obj

/-- Pushforward preserves composition of equivariant morphisms. -/
theorem pushforwardMap_comp (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    {M N P : G.QCoh} (a : M ⟶ N) (b : N ⟶ P) :
    pushforwardMap f h_target (a ≫ b) =
      pushforwardMap f h_target a ≫ pushforwardMap f h_target b :=
  by
  change System.Hom.mk _ _ = System.Hom.mk _ _
  congr 1
  exact (AlgebraicSpace.QCoh.pushforward f.obj.left).map_comp (hom a) (hom b)

/-- Pushforward along a quasi-compact quasi-separated morphism of groupoids in algebraic spaces
with cartesian target square and flat source and target maps on the target groupoid. -/
def pushforward (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) : G.QCoh ⥤ H.QCoh where
  obj := pushforwardObj f h_target
  map := pushforwardMap f h_target
  map_id := pushforwardMap_id f h_target
  map_comp := pushforwardMap_comp f h_target

/-- The underlying module of a pushed-forward equivariant object is ordinary qcqs pushforward
along the object component. -/
theorem pushforward_obj (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    ((pushforward f h_target).obj A).obj =
      (AlgebraicSpace.QCoh.pushforward f.obj.left).obj A.obj :=
  by
  rfl

/-- The equivariance map of a pushed-forward object is the transported pushforward of the
original action. -/
theorem pushforward_action (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left) (A : G.QCoh) :
    ((pushforward f h_target).obj A).action = pushforwardAction f h_target A :=
  by
  rfl

/-- The underlying map of a pushed-forward equivariant morphism is ordinary qcqs pushforward
along the object component. -/
theorem pushforward_map (f : Hom G H)
    [AlgebraicSpace.QuasiCompact f.obj.left] [AlgebraicSpace.QuasiSeparated f.obj.left]
    [AlgebraicSpace.Flat H.s.left] [AlgebraicSpace.Flat H.t.left]
    (h_target : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
    {M N : G.QCoh} (a : M ⟶ N) :
    hom ((pushforward f h_target).map a) =
      (AlgebraicSpace.QCoh.pushforward f.obj.left).map (hom a) :=
  by
  rfl

end QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace
