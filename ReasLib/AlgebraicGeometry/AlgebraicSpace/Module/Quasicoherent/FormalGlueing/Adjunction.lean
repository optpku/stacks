module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.FormalGlueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing
import all ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement

/-!
# The reverse functor and adjunction for formal glueing

The kernel of the signed pushforward comparison of a quasi-coherent glueing
triple defines a right adjoint to the canonical glueing functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.ObjectProperty
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing

/-- The `H`-leg of the reverse comparison: push the glueing isomorphism forward
along `f|_V` after the pullback–pushforward unit, identify successive
pushforwards with pushforward of the composite, and rewrite the composite along
`restrictToComplement_comp`. -/
def fromH {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] (T : category f i) :
    (Modules.pushforward (closedImmersionComplementι i)).obj T.fst.obj ⟶
      (Modules.pushforward
          (closedImmersionComplementι (inverseImageι f i) ≫ f)).obj
        ((Modules.pullback (closedImmersionComplementι (inverseImageι f i))).obj
          T.snd.obj) :=
  let j : closedImmersionComplement i ⟶ X := closedImmersionComplementι i
  let j' : closedImmersionComplement (inverseImageι f i) ⟶ Y :=
    closedImmersionComplementι (inverseImageι f i)
  let r : closedImmersionComplement (inverseImageι f i) ⟶
      closedImmersionComplement i := restrictToComplement f i
  let H : Modules (closedImmersionComplement i) := T.fst.obj
  let M : Modules (closedImmersionComplement (inverseImageι f i)) :=
    (Modules.pullback j').obj T.snd.obj
  let φ : (Modules.pullback r).obj H ⟶ M := T.iso.hom.hom
  let a : H ⟶ (Modules.pushforward r).obj M :=
    (Modules.pullbackPushforwardAdjunction r).unit.app H ≫
      (Modules.pushforward r).map φ
  let b : (Modules.pushforward j).obj H ⟶
      (Modules.pushforward j).obj ((Modules.pushforward r).obj M) :=
    (Modules.pushforward j).map a
  let c : (Modules.pushforward j).obj ((Modules.pushforward r).obj M) ⟶
      (Modules.pushforward (r ≫ j)).obj M :=
    (Modules.pushforwardComp r j).hom.app M
  let e : (Modules.pushforward (r ≫ j)).obj M ⟶
      (Modules.pushforward (j' ≫ f)).obj M :=
    eqToHom (congrArg
      (fun g : closedImmersionComplement (inverseImageι f i) ⟶ X ↦
        (Modules.pushforward g).obj M) (restrictToComplement_comp f i))
  b ≫ c ≫ e

/-- The `G`-leg of the reverse comparison: push the pullback–pushforward unit of
`j'` forward along `f`, then identify successive pushforwards with
`(f ∘ j')_*`. -/
def fromG {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] (T : category f i) :
    (Modules.pushforward f).obj T.snd.obj ⟶
      (Modules.pushforward
          (closedImmersionComplementι (inverseImageι f i) ≫ f)).obj
        ((Modules.pullback (closedImmersionComplementι (inverseImageι f i))).obj
          T.snd.obj) :=
  (Modules.pushforward f).map
      ((Modules.pullbackPushforwardAdjunction
          (closedImmersionComplementι (inverseImageι f i))).unit.app T.snd.obj) ≫
    (Modules.pushforwardComp
        (closedImmersionComplementι (inverseImageι f i)) f).hom.app
      ((Modules.pullback (closedImmersionComplementι (inverseImageι f i))).obj
        T.snd.obj)

/-- `fromG` is the restriction-unit pushforward, transported along
`pushforwardComp`. -/
theorem fromG_eq {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] (T : category f i) :
    fromG f i T =
      (Modules.pushforward f).map
          ((Modules.pullbackPushforwardAdjunction
              (closedImmersionComplementι (inverseImageι f i))).unit.app
            T.snd.obj) ≫
        (Modules.pushforwardComp
            (closedImmersionComplementι (inverseImageι f i)) f).hom.app
          ((Modules.pullback
              (closedImmersionComplementι (inverseImageι f i))).obj T.snd.obj) :=
  rfl

/-- The reverse comparison `j_* H ⊞ f_* G ⟶ (f ∘ j')_* (G|_V)`, as the copairing
of the `H`-leg and the negated `G`-leg. -/
def comparison {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] (T : category f i) :
    (Modules.pushforward (closedImmersionComplementι i)).obj T.fst.obj ⊞
        (Modules.pushforward f).obj T.snd.obj ⟶
      (Modules.pushforward
          (closedImmersionComplementι (inverseImageι f i) ≫ f)).obj
        ((Modules.pullback (closedImmersionComplementι (inverseImageι f i))).obj
          T.snd.obj) :=
  biprod.desc (fromH f i T) (-fromG f i T)

/-- `comparison` is the biproduct copairing of `fromH` and `-fromG`. -/
theorem comparison_eq {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] (T : category f i) :
    comparison f i T = biprod.desc (fromH f i T) (-fromG f i T) :=
  rfl

/-- The reverse kernel of a quasi-coherent glueing triple remains quasi-coherent
when `f` is quasi-compact and quasi-separated and `i` is of finite
presentation. -/
instance reverse_kernel_isQuasicoherent {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i]
    [QuasiCompact f] [QuasiSeparated f] [FinitePresentation i]
    (T : category f i) :
    (kernel (comparison f i T)).IsQuasicoherent :=
  sorry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A morphism of glueing triples induces a morphism of reverse comparison
arrows that equalizes the target comparison. -/
theorem reverse_map_equalizes {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] {T T' : category f i}
    (α : T ⟶ T') :
    (kernel.ι (comparison f i T) ≫
        biprod.map
          ((Modules.pushforward (closedImmersionComplementι i)).map α.fst.hom)
          ((Modules.pushforward f).map α.snd.hom)) ≫
      comparison f i T' = 0 :=
  by
    let j := closedImmersionComplementι i
    let j' := closedImmersionComplementι (inverseImageι f i)
    let r := restrictToComplement f i
    let m := (Modules.pullback j').map α.snd.hom
    have hw : (Modules.pullback r).map α.fst.hom ≫ T'.iso.hom.hom =
        T.iso.hom.hom ≫ m := by
      exact congrArg (fun k ↦ k.hom) α.w
    have ha : α.fst.hom ≫
          ((Modules.pullbackPushforwardAdjunction r).unit.app T'.fst.obj ≫
            (Modules.pushforward r).map T'.iso.hom.hom) =
        ((Modules.pullbackPushforwardAdjunction r).unit.app T.fst.obj ≫
          (Modules.pushforward r).map T.iso.hom.hom) ≫
            (Modules.pushforward r).map m := by
      exact (Modules.pullbackPushforwardAdjunction r).homEquiv_naturality_left_square
        α.fst.hom T'.iso.hom.hom T.iso.hom.hom m hw
    have he : (Modules.pushforward (r ≫ j)).map m ≫
          eqToHom (congrArg (fun g ↦ (Modules.pushforward g).obj
            ((Modules.pullback j').obj T'.snd.obj)) (restrictToComplement_comp f i)) =
        eqToHom (congrArg (fun g ↦ (Modules.pushforward g).obj
            ((Modules.pullback j').obj T.snd.obj)) (restrictToComplement_comp f i)) ≫
          (Modules.pushforward (j' ≫ f)).map m :=
      eqToHom_naturality (fun g ↦ (Modules.pushforward g).map m)
        (restrictToComplement_comp f i)
    have hH : (Modules.pushforward j).map α.fst.hom ≫ fromH f i T' =
        fromH f i T ≫ (Modules.pushforward (j' ≫ f)).map m := by
      have hn := (Modules.pushforwardComp r j).hom.naturality m
      dsimp only [Functor.comp_map] at hn
      dsimp only [fromH]
      rw [← Category.assoc, ← Functor.map_comp, ha, Functor.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc ((Modules.pushforward j).map ((Modules.pushforward r).map m)), hn]
      simp only [Category.assoc]
      rw [he]
    have hG : (Modules.pushforward f).map α.snd.hom ≫ fromG f i T' =
        fromG f i T ≫ (Modules.pushforward (j' ≫ f)).map m := by
      have hn := (Modules.pullbackPushforwardAdjunction j').unit.naturality α.snd.hom
      dsimp only [Functor.id_map, Functor.comp_map] at hn
      dsimp only [fromG]
      rw [← Category.assoc, ← Functor.map_comp, hn]
      simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
      have hc := (Modules.pushforwardComp j' f).hom.naturality m
      dsimp only [Functor.comp_map] at hc
      rw [hc]
    have hc : biprod.map ((Modules.pushforward j).map α.fst.hom)
          ((Modules.pushforward f).map α.snd.hom) ≫ comparison f i T' =
        comparison f i T ≫ (Modules.pushforward (j' ≫ f)).map m := by
      apply biprod.hom_ext'
      · simpa only [comparison, Category.assoc, biprod.inl_map_assoc,
          biprod.inl_desc, biprod.inl_desc_assoc] using hH
      · simpa only [comparison, Category.assoc, biprod.inr_map_assoc,
          biprod.inr_desc, biprod.inr_desc_assoc, Preadditive.comp_neg,
          Preadditive.neg_comp] using congrArg Neg.neg hG
    rw [Category.assoc, hc, ← Category.assoc, kernel.condition, zero_comp]



/-- The underlying module morphism of `reverse` on a morphism of glueing
triples, as the induced map of kernels. -/
def reverse_map {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] {T T' : category f i} (α : T ⟶ T') :
    kernel (comparison f i T) ⟶ kernel (comparison f i T') :=
  kernel.lift (comparison f i T')
    (kernel.ι (comparison f i T) ≫
      biprod.map
        ((Modules.pushforward (closedImmersionComplementι i)).map α.fst.hom)
        ((Modules.pushforward f).map α.snd.hom))
    (reverse_map_equalizes f i α)

/-- The induced map on reverse kernels preserves identity morphisms. -/
theorem reverse_map_id {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] (T : category f i) :
    reverse_map f i (𝟙 T) = 𝟙 (kernel (comparison f i T)) :=
  by
    apply (cancel_mono (kernel.ι _)).1
    apply biprod.hom_ext <;> simp [reverse_map, kernel.lift_ι_assoc, Category.assoc]

/-- The induced map on reverse kernels preserves composition of morphisms. -/
theorem reverse_map_comp {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i]
    {T T' T'' : category f i} (α : T ⟶ T') (β : T' ⟶ T'') :
    reverse_map f i (α ≫ β) = reverse_map f i α ≫ reverse_map f i β :=
  by
    apply (cancel_mono (kernel.ι _)).1
    apply biprod.hom_ext <;> simp [reverse_map, kernel.lift_ι_assoc, Category.assoc, Functor.map_comp]

/-- The reverse functor `QCoh(Y → X, Z) ⥤ QCoh X` sending a triple `(H, G, φ)`
to `kernel (j_* H ⊞ f_* G ⟶ (f ∘ j')_* (G|_V))`. -/
def reverse {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] :
    category f i ⥤ QCoh X where
  obj T := ⟨kernel (comparison f i T), reverse_kernel_isQuasicoherent f i T⟩
  map α := ObjectProperty.homMk (reverse_map f i α)
  map_id T := ObjectProperty.hom_ext (quasiCoherentModuleProperty X) (reverse_map_id f i T)
  map_comp α β :=
    ObjectProperty.hom_ext (quasiCoherentModuleProperty X) (reverse_map_comp f i α β)

/-- The underlying module of `reverse.obj T` is the kernel of `comparison`. -/
theorem reverse_obj {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    ((reverse f i).obj T).obj = kernel (comparison f i T) :=
  rfl

/-- The underlying module morphism of `reverse.map` is `reverse_map`. -/
theorem reverse_map_hom {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] {T T' : category f i} (α : T ⟶ T') :
    ((reverse f i).map α).hom = reverse_map f i α :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pullbackPushforward_comp_homEquiv {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) (M : X.Modules)
    (h : (Modules.pullback f).obj ((Modules.pullback g).obj F) ⟶ M) :
    (Modules.pullbackPushforwardAdjunction g).homEquiv F _
        ((Modules.pullbackPushforwardAdjunction f).homEquiv _ M h) ≫
      (Modules.pushforwardComp f g).hom.app M =
    (Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv F M
      ((Modules.pullbackCompIso f g).inv.app F ≫ h) := by
  have hu :
      ((Modules.pullbackPushforwardAdjunction g).unit.app F ≫
        (Modules.pushforward g).map
          ((Modules.pullbackPushforwardAdjunction f).unit.app
            ((Modules.pullback g).obj F))) ≫
          (Modules.pushforwardComp f g).hom.app
            ((Modules.pullback f).obj ((Modules.pullback g).obj F)) =
      (Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F ≫
        (Modules.pushforward (f ≫ g)).map
          ((Modules.pullbackCompIso f g).inv.app F) := by
    have hunit := unit_conjugateEquiv
      ((Modules.pullbackPushforwardAdjunction g).comp
        (Modules.pullbackPushforwardAdjunction f))
      (Modules.pullbackPushforwardAdjunction (f ≫ g))
      (Modules.pullbackCompIso f g).inv F
    simp only [Modules.pullbackCompIso,
      Adjunction.conjugateEquiv_leftAdjointCompIso_inv, Adjunction.comp_unit_app] at hunit
    dsimp only [Functor.comp_obj, Functor.id_obj] at hunit
    exact hunit
  simp only [Adjunction.homEquiv_apply, Functor.map_comp, Category.assoc]
  have hn := (Modules.pushforwardComp f g).hom.naturality h
  dsimp only [Functor.comp_map] at hn
  rw [hn]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k ↦ k ≫ (Modules.pushforward (f ≫ g)).map h) hu

set_option backward.isDefEq.respectTransparency false in
theorem pullbackPushforward_homEquiv_transport {S : Scheme.{u}} {X Y : AlgebraicSpace S} {a b : X ⟶ Y}
    (p : a = b) (F : Y.Modules) (M : X.Modules)
    (h : (Modules.pullback a).obj F ⟶ M) :
    (Modules.pullbackPushforwardAdjunction a).homEquiv F M h ≫
      eqToHom (congrArg (fun g ↦ (Modules.pushforward g).obj M) p) =
    (Modules.pullbackPushforwardAdjunction b).homEquiv F M
      (eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj F) p.symm) ≫ h) := by
  subst b
  simp


set_option backward.isDefEq.respectTransparency false in
theorem can_hom {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] (F : QCoh X) :
    ((can f i).hom.app F).hom =
      (Modules.pullbackCompIso (restrictToComplement f i)
        (closedImmersionComplementι i)).hom.app F.obj ≫
      eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj F.obj)
        (restrictToComplement_comp f i)) ≫
      (Modules.pullbackCompIso (closedImmersionComplementι (inverseImageι f i)) f).inv.app
        F.obj := by
  have ht {V : AlgebraicSpace S} {a b : V ⟶ X} (p : a = b) :
      (((eqToIso (congrArg QCoh.pullback p)).hom.app F).hom) =
        eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj F.obj) p) := by
    subst b
    rfl
  change
    (Modules.pullbackCompIso (restrictToComplement f i)
      (closedImmersionComplementι i)).hom.app F.obj ≫
      (((eqToIso (congrArg QCoh.pullback (restrictToComplement_comp f i))).hom.app F).hom) ≫
      (Modules.pullbackCompIso (closedImmersionComplementι (inverseImageι f i)) f).inv.app
        F.obj = _
  rw [ht (restrictToComplement_comp f i)]

set_option backward.isDefEq.respectTransparency false in
theorem fromH_homEquiv {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] (F : QCoh X)
    (T : category f i)
    (a : F.obj ⟶ (Modules.pushforward (closedImmersionComplementι i)).obj T.fst.obj) :
    a ≫ fromH f i T =
      (Modules.pullbackPushforwardAdjunction
        (closedImmersionComplementι (inverseImageι f i) ≫ f)).homEquiv F.obj _
      (eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj F.obj)
          (restrictToComplement_comp f i).symm) ≫
        (Modules.pullbackCompIso (restrictToComplement f i)
          (closedImmersionComplementι i)).inv.app F.obj ≫
        (Modules.pullback (restrictToComplement f i)).map
          (((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv
            F.obj T.fst.obj).symm a) ≫ T.iso.hom.hom) := by
  let j := closedImmersionComplementι i
  let j' := closedImmersionComplementι (inverseImageι f i)
  let r := restrictToComplement f i
  let M := (Modules.pullback j').obj T.snd.obj
  let a' := ((Modules.pullbackPushforwardAdjunction j).homEquiv F.obj T.fst.obj).symm a
  let h := (Modules.pullback r).map a' ≫ T.iso.hom.hom
  have hc := pullbackPushforward_comp_homEquiv r j F.obj M h
  dsimp only [h] at hc
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at hc
  have ht := pullbackPushforward_homEquiv_transport (restrictToComplement_comp f i) F.obj M
    ((Modules.pullbackCompIso r j).inv.app F.obj ≫ h)
  simpa only [fromH, Adjunction.homEquiv_apply, Category.assoc] using
    (congrArg (fun k ↦ k ≫ eqToHom (congrArg
      (fun g ↦ (Modules.pushforward g).obj M) (restrictToComplement_comp f i))) hc).trans ht

set_option backward.isDefEq.respectTransparency false in
theorem fromG_homEquiv {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] (F : QCoh X)
    (T : category f i)
    (b : F.obj ⟶ (Modules.pushforward f).obj T.snd.obj) :
    b ≫ fromG f i T =
      (Modules.pullbackPushforwardAdjunction
        (closedImmersionComplementι (inverseImageι f i) ≫ f)).homEquiv F.obj _
      ((Modules.pullbackCompIso (closedImmersionComplementι (inverseImageι f i)) f).inv.app
        F.obj ≫
        (Modules.pullback (closedImmersionComplementι (inverseImageι f i))).map
          (((Modules.pullbackPushforwardAdjunction f).homEquiv F.obj T.snd.obj).symm b)) := by
  let j' := closedImmersionComplementι (inverseImageι f i)
  let b' := ((Modules.pullbackPushforwardAdjunction f).homEquiv F.obj T.snd.obj).symm b
  let M := (Modules.pullback j').obj T.snd.obj
  have hh : (Modules.pullbackPushforwardAdjunction j').homEquiv _ M
        ((Modules.pullback j').map b') =
      b' ≫ (Modules.pullbackPushforwardAdjunction j').unit.app T.snd.obj := by
    have hn := (Modules.pullbackPushforwardAdjunction j').unit.naturality b'
    dsimp only [Functor.id_map, Functor.comp_map] at hn
    exact hn.symm
  have hc := pullbackPushforward_comp_homEquiv j' f F.obj M ((Modules.pullback j').map b')
  rw [hh, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at hc
  simpa only [fromG, Category.assoc] using hc


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The pairing of the pullback–pushforward units of `j` and `f` equalizes the
reverse comparison of `functor.obj F`. -/
theorem unit_equalizes {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (F : QCoh X) :
    biprod.lift
        ((Modules.pullbackPushforwardAdjunction
            (closedImmersionComplementι i)).unit.app F.obj)
        ((Modules.pullbackPushforwardAdjunction f).unit.app F.obj) ≫
      comparison f i ((functor f i).obj F) = 0 :=
  by
    rw [comparison, biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
    rw [fromH_homEquiv f i F ((functor f i).obj F)
        ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).unit.app F.obj),
      fromG_homEquiv f i F ((functor f i).obj F)
        ((Modules.pullbackPushforwardAdjunction f).unit.app F.obj)]
    apply congrArg ((Modules.pullbackPushforwardAdjunction
      (closedImmersionComplementι (inverseImageι f i) ≫ f)).homEquiv F.obj _)
    change eqToHom _ ≫
        (Modules.pullbackCompIso (restrictToComplement f i)
          (closedImmersionComplementι i)).inv.app F.obj ≫
        (Modules.pullback (restrictToComplement f i)).map
          (((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv
            F.obj _).symm
            ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).unit.app
              F.obj)) ≫ ((can f i).hom.app F).hom = _
    simp only [Adjunction.homEquiv_symm_unit, Functor.map_id, Category.id_comp,
      can_hom, Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc,
      eqToHom_refl]
    erw [(Modules.pullback (restrictToComplement f i)).map_id
        ((Modules.pullback (closedImmersionComplementι i)).obj F.obj), Category.id_comp,
      (Modules.pullbackCompIso (restrictToComplement f i)
        (closedImmersionComplementι i)).inv_hom_id_app_assoc,
      (Modules.pullbackPushforwardAdjunction f).homEquiv_symm_unit F.obj,
      (Modules.pullback (closedImmersionComplementι (inverseImageι f i))).map_id
        ((Modules.pullback f).obj F.obj), Category.comp_id]

/-- The underlying module morphism of the adjunction unit at `F`. -/
def unit_hom {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (F : QCoh X) :
    F.obj ⟶ kernel (comparison f i ((functor f i).obj F)) :=
  kernel.lift (comparison f i ((functor f i).obj F))
    (biprod.lift
      ((Modules.pullbackPushforwardAdjunction
          (closedImmersionComplementι i)).unit.app F.obj)
      ((Modules.pullbackPushforwardAdjunction f).unit.app F.obj))
    (unit_equalizes f i F)

set_option backward.isDefEq.respectTransparency false in
/-- The unit of `functor ⊣ reverse`, whose component at `F` is the map into the
reverse kernel induced by the units of `j^* ⊣ j_*` and `f^* ⊣ f_*`. -/
def unit {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] :
    𝟭 (QCoh X) ⟶ functor f i ⋙ reverse f i where
  app F := ObjectProperty.homMk (unit_hom f i F)
  naturality {F G} α := by
    apply ObjectProperty.hom_ext
    change α.hom ≫ unit_hom f i G =
      unit_hom f i F ≫ reverse_map f i ((functor f i).map α)
    apply (cancel_mono (kernel.ι (comparison f i ((functor f i).obj G)))).1
    simp only [unit_hom, reverse_map, Category.assoc, kernel.lift_ι,
      kernel.lift_ι_assoc]
    apply biprod.hom_ext
    · simpa only [functor, CatCommSqOver.toFunctorToCategoricalPullback,
        QCoh.pullback, FullSubcategory.restrict, ObjectProperty.lift, ObjectProperty.homMk, ObjectProperty.ι, inducedFunctor, Functor.comp_obj,
        Functor.id_obj, Functor.id_map,
        Functor.comp_map, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc] using
        (Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).unit.naturality α.hom
    · simpa only [functor, CatCommSqOver.toFunctorToCategoricalPullback,
        QCoh.pullback, FullSubcategory.restrict, ObjectProperty.lift, ObjectProperty.homMk, ObjectProperty.ι, inducedFunctor, Functor.comp_obj,
        Functor.id_obj, Functor.id_map,
        Functor.comp_map, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc] using
        (Modules.pullbackPushforwardAdjunction f).unit.naturality α.hom

/-- The underlying module morphism of `unit.app F` is `unit_hom`. -/
theorem unit_app {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (F : QCoh X) :
    ((unit f i).app F).hom = unit_hom f i F :=
  rfl

/-- The first component of the adjunction counit at a glueing triple, as the
adjunct of `kernel.ι ≫ biprod.fst` under `j^* ⊣ j_*`. -/
def counit_fst {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    ((functor f i).obj ((reverse f i).obj T)).fst ⟶ T.fst :=
  ObjectProperty.homMk
    (((Modules.pullbackPushforwardAdjunction
            (closedImmersionComplementι i)).homEquiv
        ((reverse f i).obj T).obj T.fst.obj).symm
      (kernel.ι (comparison f i T) ≫ biprod.fst))

/-- The second component of the adjunction counit at a glueing triple, as the
adjunct of `kernel.ι ≫ biprod.snd` under `f^* ⊣ f_*`. -/
def counit_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    ((functor f i).obj ((reverse f i).obj T)).snd ⟶ T.snd :=
  ObjectProperty.homMk
    (((Modules.pullbackPushforwardAdjunction f).homEquiv
        ((reverse f i).obj T).obj T.snd.obj).symm
      (kernel.ι (comparison f i T) ≫ biprod.snd))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Compatibility of `counit_fst` and `counit_snd` with the glueing
isomorphisms. -/
theorem counit_w {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    (pullback (restrictToComplement f i)).map (counit_fst f i T) ≫ T.iso.hom =
      ((functor f i).obj ((reverse f i).obj T)).iso.hom ≫
        (pullback (closedImmersionComplementι (inverseImageι f i))).map
          (counit_snd f i T) :=
  by
    let F := (reverse f i).obj T
    let a : F.obj ⟶ (Modules.pushforward (closedImmersionComplementι i)).obj T.fst.obj :=
      kernel.ι (comparison f i T) ≫ biprod.fst
    let b : F.obj ⟶ (Modules.pushforward f).obj T.snd.obj :=
      kernel.ι (comparison f i T) ≫ biprod.snd
    have heq : a ≫ fromH f i T = b ≫ fromG f i T := by
      have h := kernel.condition (comparison f i T)
      apply sub_eq_zero.mp
      change (kernel.ι (comparison f i T) ≫ biprod.fst) ≫ fromH f i T -
        (kernel.ι (comparison f i T) ≫ biprod.snd) ≫ fromG f i T = 0
      simpa only [comparison, biprod.desc_eq, Preadditive.comp_add,
        Preadditive.comp_neg, sub_eq_add_neg, Category.assoc] using h
    rw [fromH_homEquiv f i F T a, fromG_homEquiv f i F T b] at heq
    have h := ((Modules.pullbackPushforwardAdjunction
      (closedImmersionComplementι (inverseImageι f i) ≫ f)).homEquiv F.obj _).injective heq
    apply ObjectProperty.hom_ext
    change (Modules.pullback (restrictToComplement f i)).map
        (((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv
          F.obj T.fst.obj).symm a) ≫ T.iso.hom.hom =
      ((can f i).hom.app F).hom ≫
        (Modules.pullback (closedImmersionComplementι (inverseImageι f i))).map
          (((Modules.pullbackPushforwardAdjunction f).homEquiv F.obj T.snd.obj).symm b)
    rw [can_hom]
    have hh := congrArg (fun k ↦
      (Modules.pullbackCompIso (restrictToComplement f i)
        (closedImmersionComplementι i)).hom.app F.obj ≫
      eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj F.obj)
        (restrictToComplement_comp f i)) ≫ k) h
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_app_assoc] using hh

/-- The component of the adjunction counit at a glueing triple. -/
def counit_app {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    (functor f i).obj ((reverse f i).obj T) ⟶ T where
  fst := counit_fst f i T
  snd := counit_snd f i T
  w := counit_w f i T

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The counit of `functor ⊣ reverse`, whose components are the adjuncts of the
kernel inclusions under `j^* ⊣ j_*` and `f^* ⊣ f_*`. -/
def counit {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] :
    reverse f i ⋙ functor f i ⟶ 𝟭 (category f i) where
  app := counit_app f i
  naturality {T T'} α := by
    apply CategoricalPullback.Hom.ext
    · apply ObjectProperty.hom_ext
      change (Modules.pullback _).map (reverse_map f i α) ≫
          ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ =
        ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ ≫ α.fst.hom
      rw [← Adjunction.homEquiv_naturality_left_symm,
        ← Adjunction.homEquiv_naturality_right_symm]
      apply congrArg
      simp only [reverse_map, kernel.lift_ι_assoc, Category.assoc,
        biprod.map_fst, biprod.map_snd, biprod.map_fst_assoc, biprod.map_snd_assoc]
    · apply ObjectProperty.hom_ext
      change (Modules.pullback _).map (reverse_map f i α) ≫
          ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ =
        ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ ≫ α.snd.hom
      rw [← Adjunction.homEquiv_naturality_left_symm,
        ← Adjunction.homEquiv_naturality_right_symm]
      apply congrArg
      simp only [reverse_map, kernel.lift_ι_assoc, Category.assoc,
        biprod.map_fst, biprod.map_snd, biprod.map_fst_assoc, biprod.map_snd_assoc]

/-- The first component of `counit.app T` is `counit_fst`. -/
theorem counit_app_fst {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    ((counit f i).app T).fst = counit_fst f i T :=
  rfl

/-- The second component of `counit.app T` is `counit_snd`. -/
theorem counit_app_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X)
    (i : Z ⟶ X) [IsClosedImmersion i] [QuasiCompact f] [QuasiSeparated f]
    [FinitePresentation i] (T : category f i) :
    ((counit f i).app T).snd = counit_snd f i T :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical kernel unit and projection counit satisfy the left triangle
identity on quasi-coherent modules. -/
theorem functor_reverse_left_triangle {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] (F : QCoh X) :
    (functor f i).map ((unit f i).app F) ≫
      (counit f i).app ((functor f i).obj F) = 𝟙 ((functor f i).obj F) :=
  by
  apply CategoricalPullback.Hom.ext
  · apply ObjectProperty.hom_ext
    change (Modules.pullback _).map (unit_hom f i F) ≫
      ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ = 𝟙 _
    rw [← Adjunction.homEquiv_naturality_left_symm]
    rw [unit_hom, kernel.lift_ι_assoc]
    exact (congrArg
      ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv F.obj _).symm
      (biprod.lift_fst
        ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).unit.app F.obj)
        ((Modules.pullbackPushforwardAdjunction f).unit.app F.obj))).trans
      ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv_symm_unit F.obj)
  · apply ObjectProperty.hom_ext
    change (Modules.pullback _).map (unit_hom f i F) ≫
      ((Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm _ = 𝟙 _
    rw [← Adjunction.homEquiv_naturality_left_symm]
    rw [unit_hom, kernel.lift_ι_assoc]
    exact (congrArg
      ((Modules.pullbackPushforwardAdjunction f).homEquiv F.obj _).symm
      (biprod.lift_snd
        ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).unit.app F.obj)
        ((Modules.pullbackPushforwardAdjunction f).unit.app F.obj))).trans
      ((Modules.pullbackPushforwardAdjunction f).homEquiv_symm_unit F.obj)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical kernel unit and projection counit satisfy the right triangle
identity on quasi-coherent glueing triples. -/
theorem functor_reverse_right_triangle {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] (T : category f i) :
    (unit f i).app ((reverse f i).obj T) ≫
      (reverse f i).map ((counit f i).app T) = 𝟙 ((reverse f i).obj T) :=
  by
  apply ObjectProperty.hom_ext
  change unit_hom f i ((reverse f i).obj T) ≫
    reverse_map f i ((counit f i).app T) = 𝟙 _
  apply (cancel_mono (kernel.ι (comparison f i T))).1
  apply biprod.hom_ext <;>
    simp [unit_hom, reverse_map, kernel.lift_ι_assoc, Category.assoc, counit, counit_app,
      counit_fst, counit_snd]
  · have h := ((Modules.pullbackPushforwardAdjunction (closedImmersionComplementι i)).homEquiv
        ((reverse f i).obj T).obj T.fst.obj).apply_symm_apply
        (kernel.ι (comparison f i T) ≫ biprod.fst)
    rw [Adjunction.homEquiv_apply] at h
    simpa only [Category.id_comp] using h
  · have h := ((Modules.pullbackPushforwardAdjunction f).homEquiv
        ((reverse f i).obj T).obj T.snd.obj).apply_symm_apply
        (kernel.ι (comparison f i T) ≫ biprod.snd)
    rw [Adjunction.homEquiv_apply] at h
    simpa only [Category.id_comp] using h

/-- The kernel of the signed pushforward comparison is right adjoint to the
canonical functor sending a quasi-coherent module to its glueing triple. -/
def functorReverseAdjunction {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] :
    functor f i ⊣ reverse f i where
  unit := unit f i
  counit := counit f i
  left_triangle_components := functor_reverse_left_triangle f i
  right_triangle_components := functor_reverse_right_triangle f i

/-- The unit of `functorReverseAdjunction` is the reverse-kernel unit. -/
theorem functorReverseAdjunction_unit {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] :
    (functorReverseAdjunction f i).unit = unit f i :=
  rfl

/-- The counit of `functorReverseAdjunction` is the reverse-kernel counit. -/
theorem functorReverseAdjunction_counit {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] :
    (functorReverseAdjunction f i).counit = counit f i :=
  rfl

/-- The canonical glueing functor is a left adjoint, with right adjoint
`reverse`. -/
instance functor_isLeftAdjoint {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] :
    (functor f i).IsLeftAdjoint :=
  ⟨reverse f i, ⟨functorReverseAdjunction f i⟩⟩

/-- The reverse functor is a right adjoint, with left adjoint `functor`. -/
instance reverse_isRightAdjoint {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i]
    [FinitePresentation i] [IsFormalGlueing f i] :
    (reverse f i).IsRightAdjoint :=
  ⟨functor f i, ⟨functorReverseAdjunction f i⟩⟩
end AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing
