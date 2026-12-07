module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ProjectionFormula
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.CategoryTheory.Sites.Topos.ModuleTensor

/-! # Tensor comparisons for algebraic-space modules

The commutative and underlying-ring structure sheaves give naturally isomorphic direct images.
These presentations determine a direct-image tensor comparison and its pullback adjunction
transpose. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open RingedSite.ToposHom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.DirectTensorComparison

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The symmetry on modules induced by the commutative module equivalence. -/
@[implicit_reducible]
def symmetric (Z : AlgebraicSpace S) : SymmetricCategory Z.Modules :=
  inferInstanceAs (SymmetricCategory (CategoryTheory.Monoidal.Transported (commModulesEquivalence Z)))

/-- The ringed-topos morphism on the commutative structure-ring presentations. -/
abbrev legacy := toRingedToposHom f (A := commStructureSheaf Y)
  (B := commStructureSheaf X) (structureSheafMap f)

/-- Direct image transported through the commutative module presentations. -/
def transported : X.Modules ⥤ Y.Modules :=
  toCommModules X ⋙ (legacy f).modulePushforward ⋙ ofCommModules Y

/-- The underlying direct-image comparison from the commutative presentation. -/
def forwardUnderlying (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj ((transported f).obj M) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj ((pushforward f).obj M) :=
  (ModulePushforward.forgetIso (legacy f)).hom.app ((toCommModules X).obj M) ≫
    (ModulePushforward.forgetIso (ringedToposHom f)).inv.app M

/-- The underlying direct-image comparison to the commutative presentation. -/
def backwardUnderlying (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj ((pushforward f).obj M) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj ((transported f).obj M) :=
  (ModulePushforward.forgetIso (ringedToposHom f)).hom.app M ≫
    (ModulePushforward.forgetIso (legacy f)).inv.app ((toCommModules X).obj M)

/-- The specified carrier comparisons are inverse before imposing module laws. -/
theorem underlying_inverse_laws (M : X.Modules) :
    forwardUnderlying f M ≫ backwardUnderlying f M = 𝟙 _ ∧
      backwardUnderlying f M ≫ forwardUnderlying f M = 𝟙 _ := by
  let e := (ModulePushforward.forgetIso (legacy f)).app ((toCommModules X).obj M) ≪≫
    ((ModulePushforward.forgetIso (ringedToposHom f)).app M).symm
  exact ⟨e.hom_inv_id, e.inv_hom_id⟩

/-- The forward comparison preserves addition and multiplication by scalars. -/
theorem forward_laws (M : X.Modules) :
    (∀ U (x y : ((transported f).obj M).val.obj U),
      Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M) U (x + y) =
        Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M) U x +
          Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M) U y) ∧
    (∀ U (r : (structureSheaf Y).obj.obj U) (x : ((transported f).obj M).val.obj U),
      Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M) U (r • x) =
        r • Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M) U x) := sorry

/-- The backward comparison preserves addition and multiplication by scalars. -/
theorem backward_laws (M : X.Modules) :
    (∀ U (x y : ((pushforward f).obj M).val.obj U),
      Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M) U (x + y) =
        Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M) U x +
          Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M) U y) ∧
    (∀ U (r : (structureSheaf Y).obj.obj U) (x : ((pushforward f).obj M).val.obj U),
      Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M) U (r • x) =
        r • Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M) U x) := by
  let a := Sheaf.InternalModule.underlyingApp (structureSheaf Y) (forwardUnderlying f M)
  let b := Sheaf.InternalModule.underlyingApp (structureSheaf Y) (backwardUnderlying f M)
  have hab (U) (x : ((transported f).obj M).val.obj U) : b U (a U x) = x :=
    congrArg (fun k ↦ k.hom.app U x) (underlying_inverse_laws f M).1
  have hba (U) (x : ((pushforward f).obj M).val.obj U) : a U (b U x) = x :=
    congrArg (fun k ↦ k.hom.app U x) (underlying_inverse_laws f M).2
  have ha (U) (x y : ((transported f).obj M).val.obj U) :
      a U (x + y) = a U x + a U y := (forward_laws f M).1 U x y
  have hs (U) (r : (structureSheaf Y).obj.obj U)
      (x : ((transported f).obj M).val.obj U) :
      a U (r • x) = r • a U x := (forward_laws f M).2 U r x
  constructor
  · intro U x y
    apply Function.LeftInverse.injective (hab U)
    change a U (b U (x + y)) = a U (b U x + b U y)
    calc
      _ = x + y := hba U (x + y)
      _ = a U (b U x) + a U (b U y) :=
        congrArg₂ (· + ·) (hba U x).symm (hba U y).symm
      _ = _ := (ha U (b U x) (b U y)).symm
  · intro U r x
    apply Function.LeftInverse.injective (hab U)
    change a U (b U (r • x)) = a U (r • b U x)
    calc
      _ = r • x := hba U (r • x)
      _ = r • a U (b U x) := congrArg (r • ·) (hba U x).symm
      _ = _ := (hs U r (b U x)).symm

/-- The module direct-image comparison from the commutative presentation. -/
def forward (M : X.Modules) : (transported f).obj M ⟶ (pushforward f).obj M :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf Y) (forwardUnderlying f M)
    (forward_laws f M).1 (forward_laws f M).2

/-- The module direct-image comparison to the commutative presentation. -/
def backward (M : X.Modules) : (pushforward f).obj M ⟶ (transported f).obj M :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf Y) (backwardUnderlying f M)
    (backward_laws f M).1 (backward_laws f M).2

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The direct-image comparisons are inverse to each other and natural in the module. -/
theorem pushforwardIso_laws :
    (∀ M, forward f M ≫ backward f M = 𝟙 _) ∧
    (∀ M, backward f M ≫ forward f M = 𝟙 _) ∧
    (∀ {M N : X.Modules} (g : M ⟶ N),
      (transported f).map g ≫ forward f N = forward f M ≫ (pushforward f).map g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M
    ext U x
    exact congrArg (fun k ↦ k.hom.app U x) (underlying_inverse_laws f M).1
  · intro M
    ext U x
    exact congrArg (fun k ↦ k.hom.app U x) (underlying_inverse_laws f M).2
  · intro M N g
    let e : transported f ⋙ Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y) ≅
        pushforward f ⋙ Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y) :=
      Functor.isoWhiskerLeft (toCommModules X) (ModulePushforward.forgetIso (legacy f)) ≪≫
        (ModulePushforward.forgetIso (ringedToposHom f)).symm
    ext U x
    exact congrArg (fun k ↦ k.hom.app U x) (e.hom.naturality g)

/-- The commutative and underlying-ring presentations give naturally isomorphic direct images. -/
def pushforwardIso : transported f ≅ pushforward f :=
  NatIso.ofComponents (fun M ↦
    { hom := forward f M
      inv := backward f M
      hom_inv_id := (pushforwardIso_laws f).1 M
      inv_hom_id := (pushforwardIso_laws f).2.1 M })
    (fun g ↦ (pushforwardIso_laws f).2.2 g)

/-- The tensor maps of the explicit equivalence insert its actual units;
the two monoidal presentations are not identified by definitional equality. -/
def transportedTensor (P Q : X.Modules) :
    (transported f).obj P ⊗ (transported f).obj Q ⟶ (transported f).obj (P ⊗ Q) :=
  (ofCommModules Y).map
    (((commModulesEquivalence Y).unitIso.inv.app
        ((legacy f).modulePushforward.obj ((toCommModules X).obj P)) ⊗ₘ
      (commModulesEquivalence Y).unitIso.inv.app
        ((legacy f).modulePushforward.obj ((toCommModules X).obj Q))) ≫
      modulePushforward_tensorComparison f (A := commStructureSheaf Y)
        (B := commStructureSheaf X) (structureSheafMap f)
        ((toCommModules X).obj P) ((toCommModules X).obj Q) ≫
      (legacy f).modulePushforward.map
        ((commModulesEquivalence X).unitIso.hom.app
          (((toCommModules X).obj P) ⊗ ((toCommModules X).obj Q))))

/-- The canonical tensor comparison for direct image on the actual module categories. -/
def pushforwardTensor (P Q : X.Modules) :
    (pushforward f).obj P ⊗ (pushforward f).obj Q ⟶ (pushforward f).obj (P ⊗ Q) :=
  ((pushforwardIso f).inv.app P ⊗ₘ (pushforwardIso f).inv.app Q) ≫
    transportedTensor f P Q ≫
      (pushforwardIso f).hom.app (P ⊗ Q)

section CartesianTensorCalculation

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory.CartesianMonoidalCategory

/-- The cartesian comparison used by the actual tensorator preserves the
first projection. This identifies its product behavior without changing data. -/
@[reassoc]
theorem typePushforward_prodLax_fst
    (P Q : Sheaf (smallEtaleTopology X) (Type u)) :
    typePushforward_prodLax f P Q ≫ (typePushforward f).map (fst P Q) =
      fst ((typePushforward f).obj P) ((typePushforward f).obj Q) := by
  let adj := (morphismOfTopoi f).adjunction
  unfold typePushforward_prodLax
  erw [← adj.homEquiv_naturality_right]
  erw [Category.assoc, tensorHom_fst, ← Category.assoc,
    CartesianMonoidalCategory.prodComparison_fst, adj.homEquiv_naturality_left]
  erw [← adj.homEquiv_symm_id P, Equiv.apply_symm_apply, Category.comp_id]

/-- The same cartesian comparison preserves the second projection. -/
@[reassoc]
theorem typePushforward_prodLax_snd
    (P Q : Sheaf (smallEtaleTopology X) (Type u)) :
    typePushforward_prodLax f P Q ≫ (typePushforward f).map (snd P Q) =
      snd ((typePushforward f).obj P) ((typePushforward f).obj Q) := by
  let adj := (morphismOfTopoi f).adjunction
  unfold typePushforward_prodLax
  erw [← adj.homEquiv_naturality_right]
  erw [Category.assoc, tensorHom_snd, ← Category.assoc,
    CartesianMonoidalCategory.prodComparison_snd, adj.homEquiv_naturality_left]
  erw [← adj.homEquiv_symm_id Q, Equiv.apply_symm_apply, Category.comp_id]

/-- The specified cartesian tensorator is the mate of a pair of maps.
This form also allows postcomposition with a pure-tensor section map. -/
theorem typePushforward_prodLax_mate
    (M N : Sheaf (smallEtaleTopology Y) (Type u))
    (P Q : Sheaf (smallEtaleTopology X) (Type u))
    (a : (morphismOfTopoi f).inverseImage.obj M ⟶ P)
    (b : (morphismOfTopoi f).inverseImage.obj N ⟶ Q) :
    (morphismOfTopoi f).adjunction.homEquiv _ _
        (prodComparison (morphismOfTopoi f).inverseImage M N ≫ (a ⊗ₘ b)) =
      ((morphismOfTopoi f).adjunction.homEquiv _ _ a ⊗ₘ
        (morphismOfTopoi f).adjunction.homEquiv _ _ b) ≫
        typePushforward_prodLax f P Q := by
  let adj := (morphismOfTopoi f).adjunction
  apply adj.homEquiv _ _ |>.symm.injective
  erw [Equiv.symm_apply_apply]
  rw [adj.homEquiv_naturality_left_symm]
  unfold typePushforward_prodLax
  erw [Equiv.symm_apply_apply]
  have hn := prodComparison_natural (morphismOfTopoi f).inverseImage
    (adj.homEquiv _ _ a) (adj.homEquiv _ _ b)
  erw [← Category.assoc, hn]
  simp only [Category.assoc, tensorHom_comp_tensorHom]
  have ha := (adj.homEquiv _ _).symm_apply_apply a
  have hb := (adj.homEquiv _ _).symm_apply_apply b
  change (morphismOfTopoi f).inverseImage.map (adj.homEquiv _ _ a) ≫
    adj.counit.app P = a at ha
  change (morphismOfTopoi f).inverseImage.map (adj.homEquiv _ _ b) ≫
    adj.counit.app Q = b at hb
  exact congrArg (fun k ↦ prodComparison (morphismOfTopoi f).inverseImage M N ≫ k)
    (congrArg₂ (fun v w ↦ v ⊗ₘ w) ha hb).symm

/-- Evaluating the cartesian direct-image comparison on a chart gives the
pair of the two chart evaluations. -/
theorem typePushforward_prodLax_evaluation
    (P Q : Sheaf (smallEtaleTopology X) (Type u))
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((typePushforward f).obj P).obj.obj (Opposite.op V))
    (y : ((typePushforward f).obj Q).obj.obj (Opposite.op V)) :
    EtaleTopos.extensionEvaluation X (P ⊗ Q) a
      ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y)) =
    (EtaleTopos.extensionEvaluation X P a x,
      EtaleTopos.extensionEvaluation X Q a y) := by
  apply Prod.ext
  · have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (fst P Q) a)
      ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))
    have hp := congrArg (fun k ↦ k.hom.app (Opposite.op V) (x, y))
      (typePushforward_prodLax_fst f P Q)
    change (((typePushforward f).map (fst P Q)).hom.app (Opposite.op V)
      ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))) = x at hp
    change EtaleTopos.extensionEvaluation X P a
      (((typePushforward f).map (fst P Q)).hom.app (Opposite.op V)
        ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))) = _ at hn
    rw [hp] at hn
    exact hn.symm
  · have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (snd P Q) a)
      ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))
    have hp := congrArg (fun k ↦ k.hom.app (Opposite.op V) (x, y))
      (typePushforward_prodLax_snd f P Q)
    change (((typePushforward f).map (snd P Q)).hom.app (Opposite.op V)
      ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))) = y at hp
    change EtaleTopos.extensionEvaluation X Q a
      (((typePushforward f).map (snd P Q)).hom.app (Opposite.op V)
        ((typePushforward_prodLax f P Q).hom.app (Opposite.op V) (x, y))) = _ at hn
    rw [hp] at hn
    exact hn.symm

end CartesianTensorCalculation

/-- The commutative direct-image tensor comparison evaluates on pure local
 tensors by its specified cartesian underlying map. This is a sheafification
 computation, so it does not assume that all sections are pure tensors. -/
theorem modulePushforward_tensorComparison_tensorSection
    {A : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}
    {B : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (φ : (etaleRingedSite Y A).structureSheaf ⟶
      (ringPushforward f).obj (etaleRingedSite X B).structureSheaf)
    (P Q : SheafOfModules.{u} (etaleRingedSite X B).structureSheaf)
    (U : (smallEtaleSite Y)ᵒᵖ)
    (x : ((toRingedToposHom f φ).modulePushforward.obj P).val.obj U)
    (y : ((toRingedToposHom f φ).modulePushforward.obj Q).val.obj U) :
    (modulePushforward_tensorComparison f φ P Q).val.app U
        (SheafOfModules.RingedSite.tensorSection A U x y) =
      (modulePushforward_tensorUnderlying f φ P Q).hom.app U (x, y) := by
  exact SheafOfModules.RingedSite.BilinearMap.hom_tensorSection
    (O := A) (modulePushforward_tensorBilinear f φ P Q) U x y

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- On every supplied chart, the existing commutative direct-image tensor
comparison evaluates to the tensor of the two evaluated sections. -/
theorem modulePushforward_tensorComparison_evaluation
    {A : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}
    {B : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (φ : (etaleRingedSite Y A).structureSheaf ⟶
      (ringPushforward f).obj (etaleRingedSite X B).structureSheaf)
    (P Q : SheafOfModules.{u} (etaleRingedSite X B).structureSheaf)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((toRingedToposHom f φ).modulePushforward.obj P).val.obj (Opposite.op V))
    (y : ((toRingedToposHom f φ).modulePushforward.obj Q).val.obj (Opposite.op V)) :
    EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (etaleRingedSite X B).structureSheaf).obj
        (P ⊗ Q)) a
      (((ModulePushforward.forgetIso (toRingedToposHom f φ)).hom.app (P ⊗ Q)).hom.app
        (Opposite.op V)
        ((modulePushforward_tensorComparison f φ P Q).val.app (Opposite.op V)
          (SheafOfModules.RingedSite.tensorSection A (Opposite.op V) x y))) =
    (tensorSectionUnderlying B P Q).hom.app (Opposite.op U)
      (EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (etaleRingedSite X B).structureSheaf).obj P) a
        (((ModulePushforward.forgetIso (toRingedToposHom f φ)).hom.app P).hom.app
          (Opposite.op V) x),
       EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (etaleRingedSite X B).structureSheaf).obj Q) a
        (((ModulePushforward.forgetIso (toRingedToposHom f φ)).hom.app Q).hom.app
          (Opposite.op V) y)) := by
  rw [modulePushforward_tensorComparison_tensorSection]
  let e := ModulePushforward.forgetIso (toRingedToposHom f φ)
  let F := (Sheaf.InternalModule.ToInternal.underlying
    (etaleRingedSite X B).structureSheaf).obj P
  let G := (Sheaf.InternalModule.ToInternal.underlying
    (etaleRingedSite X B).structureSheaf).obj Q
  let z := (typePushforward_prodLax f F G).hom.app (Opposite.op V)
    ((e.hom.app P).hom.app (Opposite.op V) x,
      (e.hom.app Q).hom.app (Opposite.op V) y)
  have he := congrArg (fun k ↦ k.hom.app (Opposite.op V)
    (((typePushforward f).map (tensorSectionUnderlying B P Q)).hom.app
      (Opposite.op V) z)) (e.inv_hom_id_app (P ⊗ Q))
  change (e.hom.app (P ⊗ Q)).hom.app (Opposite.op V)
    ((e.inv.app (P ⊗ Q)).hom.app (Opposite.op V)
      (((typePushforward f).map (tensorSectionUnderlying B P Q)).hom.app
        (Opposite.op V) z)) = _ at he
  change EtaleTopos.extensionEvaluation X _ a
    ((e.hom.app (P ⊗ Q)).hom.app (Opposite.op V)
      ((e.inv.app (P ⊗ Q)).hom.app (Opposite.op V)
        (((typePushforward f).map (tensorSectionUnderlying B P Q)).hom.app
          (Opposite.op V) z))) = _
  rw [he]
  have hn := ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_naturality X (tensorSectionUnderlying B P Q) a) z
  refine hn.trans ?_
  exact congrArg ((tensorSectionUnderlying B P Q).hom.app (Opposite.op U))
    (typePushforward_prodLax_evaluation f F G V a _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual direct-image tensorator sends a pure section through its
specified backward comparisons before applying the transported tensorator. -/
theorem pushforwardTensor_tensorSection (P Q : X.Modules)
    (U : (smallEtaleSite Y)ᵒᵖ)
    (x : ((pushforward f).obj P).val.obj U)
    (y : ((pushforward f).obj Q).val.obj U) :
    (pushforwardTensor f P Q).val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
        (F := (toCommModules Y).obj ((pushforward f).obj P))
        (G := (toCommModules Y).obj ((pushforward f).obj Q)) U x y) =
    (forward f (P ⊗ Q)).val.app U
      ((transportedTensor f P Q).val.app U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
          (F := (toCommModules Y).obj ((transported f).obj P))
          (G := (toCommModules Y).obj ((transported f).obj Q)) U
          ((backward f P).val.app U x) ((backward f Q).val.app U y))) := by
  exact congrArg (fun z ↦ (forward f (P ⊗ Q)).val.app U
    ((transportedTensor f P Q).val.app U z))
      (SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Y)
        ((toCommModules Y).map (backward f P))
        ((toCommModules Y).map (backward f Q)) U x y)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The coefficient-equivalence units in the transported tensorator act by
their specified identity maps on section carriers. -/
theorem transportedTensor_tensorSection (P Q : X.Modules)
    (U : (smallEtaleSite Y)ᵒᵖ)
    (x : ((transported f).obj P).val.obj U)
    (y : ((transported f).obj Q).val.obj U) :
    (transportedTensor f P Q).val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
        (F := (toCommModules Y).obj ((transported f).obj P))
        (G := (toCommModules Y).obj ((transported f).obj Q)) U x y) =
    ((legacy f).modulePushforward.map
      ((commModulesEquivalence X).unitIso.hom.app
        ((toCommModules X).obj P ⊗ (toCommModules X).obj Q))).val.app U
      ((modulePushforward_tensorComparison f (A := commStructureSheaf Y)
        (B := commStructureSheaf X) (structureSheafMap f)
        ((toCommModules X).obj P) ((toCommModules X).obj Q)).val.app U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
          (F := (legacy f).modulePushforward.obj ((toCommModules X).obj P))
          (G := (legacy f).modulePushforward.obj ((toCommModules X).obj Q)) U x y)) := by
  exact congrArg (fun z ↦
    ((legacy f).modulePushforward.map
      ((commModulesEquivalence X).unitIso.hom.app
        ((toCommModules X).obj P ⊗ (toCommModules X).obj Q))).val.app U
      ((modulePushforward_tensorComparison f (A := commStructureSheaf Y)
        (B := commStructureSheaf X) (structureSheafMap f)
        ((toCommModules X).obj P) ((toCommModules X).obj Q)).val.app U z))
      (SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Y)
        ((commModulesEquivalence Y).unitIso.inv.app
          ((legacy f).modulePushforward.obj ((toCommModules X).obj P)))
        ((commModulesEquivalence Y).unitIso.inv.app
          ((legacy f).modulePushforward.obj ((toCommModules X).obj Q))) U x y)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the forward comparison cancels its actual forgetful inverse. -/
theorem forward_forget (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map (forward f M) ≫
      (ModulePushforward.forgetIso (ringedToposHom f)).hom.app M =
    (ModulePushforward.forgetIso (legacy f)).hom.app ((toCommModules X).obj M) := by
  change forwardUnderlying f M ≫ _ = _
  simp only [forwardUnderlying, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the backward comparison cancels its commutative forgetful inverse. -/
theorem backward_forget (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map (backward f M) ≫
      (ModulePushforward.forgetIso (legacy f)).hom.app ((toCommModules X).obj M) =
    (ModulePushforward.forgetIso (ringedToposHom f)).hom.app M := by
  change backwardUnderlying f M ≫ _ = _
  simp only [backwardUnderlying, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 6000000 in
/-- Evaluation of the specified actual direct-image tensorator on every chart.
The coefficient-equivalence units and both forgetful comparisons are retained
until their naturality and inverse laws cancel them. -/
theorem pushforwardTensor_evaluation (P Q : X.Modules)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((pushforward f).obj P).val.obj (Opposite.op V))
    (y : ((pushforward f).obj Q).val.obj (Opposite.op V)) :
    EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj (P ⊗ Q)) a
      (((ModulePushforward.forgetIso (ringedToposHom f)).hom.app (P ⊗ Q)).hom.app
        (Opposite.op V)
        ((pushforwardTensor f P Q).val.app (Opposite.op V)
          (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
            (F := (toCommModules Y).obj ((pushforward f).obj P))
            (G := (toCommModules Y).obj ((pushforward f).obj Q))
            (Opposite.op V) x y))) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) (Opposite.op U)
      (EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj P) a
        (((ModulePushforward.forgetIso (ringedToposHom f)).hom.app P).hom.app
          (Opposite.op V) x))
      (EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj Q) a
        (((ModulePushforward.forgetIso (ringedToposHom f)).hom.app Q).hom.app
          (Opposite.op V) y)) := by
  rw [pushforwardTensor_tensorSection, transportedTensor_tensorSection]
  let e := ModulePushforward.forgetIso (legacy f)
  let h := (commModulesEquivalence X).unitIso.hom.app
    ((toCommModules X).obj P ⊗ (toCommModules X).obj Q)
  let z := (modulePushforward_tensorComparison f (A := commStructureSheaf Y)
        (B := commStructureSheaf X) (structureSheafMap f)
    ((toCommModules X).obj P) ((toCommModules X).obj Q)).val.app (Opposite.op V)
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
        (F := (legacy f).modulePushforward.obj ((toCommModules X).obj P))
        (G := (legacy f).modulePushforward.obj ((toCommModules X).obj Q)) (Opposite.op V)
        ((backward f P).val.app (Opposite.op V) x)
        ((backward f Q).val.app (Opposite.op V) y))
  have hf := congrArg (fun k ↦ k.hom.app (Opposite.op V)
    (((legacy f).modulePushforward.map h).val.app (Opposite.op V) z))
    (forward_forget f (P ⊗ Q))
  change ((ModulePushforward.forgetIso (ringedToposHom f)).hom.app (P ⊗ Q)).hom.app
    (Opposite.op V) ((forward f (P ⊗ Q)).val.app (Opposite.op V)
      (((legacy f).modulePushforward.map h).val.app (Opposite.op V) z)) = _ at hf
  rw [hf]
  have hi : (Sheaf.InternalModule.ToInternal.underlying
      (etaleRingedSite X (commStructureSheaf X)).structureSheaf).map h = 𝟙 _ := by
    ext W w
    rfl
  have hn₀ := e.hom.naturality h
  dsimp only [Functor.comp_map] at hn₀
  have hm := (congrArg (fun k ↦ (legacy f).toTopos.pushforward.map k) hi).trans
    ((legacy f).toTopos.pushforward.map_id _)
  have hn₁ := hn₀.trans
    ((congrArg (fun k ↦ e.hom.app
      ((toCommModules X).obj P ⊗ (toCommModules X).obj Q) ≫ k) hm).trans
        (Category.comp_id _))
  have hn := congrArg (fun k ↦ k.hom.app (Opposite.op V) z) hn₁
  change (e.hom.app ((toCommModules X).obj (P ⊗ Q))).hom.app (Opposite.op V)
    (((legacy f).modulePushforward.map h).val.app (Opposite.op V) z) =
      (e.hom.app ((toCommModules X).obj P ⊗ (toCommModules X).obj Q)).hom.app
        (Opposite.op V) z at hn
  refine (congrArg (fun w ↦ EtaleTopos.extensionEvaluation X
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj (P ⊗ Q)) a w) hn).trans ?_
  have hc := modulePushforward_tensorComparison_evaluation f (A := commStructureSheaf Y)
    (B := commStructureSheaf X) (structureSheafMap f)
    ((toCommModules X).obj P) ((toCommModules X).obj Q) V a
    ((backward f P).val.app (Opposite.op V) x)
    ((backward f Q).val.app (Opposite.op V) y)
  have hp := congrArg (fun k ↦ k.hom.app (Opposite.op V) x) (backward_forget f P)
  have hq := congrArg (fun k ↦ k.hom.app (Opposite.op V) y) (backward_forget f Q)
  change (e.hom.app ((toCommModules X).obj P)).hom.app (Opposite.op V)
    ((backward f P).val.app (Opposite.op V) x) = _ at hp
  change (e.hom.app ((toCommModules X).obj Q)).hom.app (Opposite.op V)
    ((backward f Q).val.app (Opposite.op V) y) = _ at hq
  refine hc.trans ?_
  exact congrArg₂ (fun v w ↦
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) (Opposite.op U)
      (EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj P) a v)
      (EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj Q) a w)) hp hq

set_option backward.isDefEq.respectTransparency false in
/-- The actual tensorator sends pure sections to pure sections at every
actual right Kan projection. -/
theorem pushforwardTensor_projection (P Q : X.Modules)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((pushforward f).obj P).val.obj (Opposite.op V))
    (y : ((pushforward f).obj Q).val.obj (Opposite.op V)) :
    pushforwardSectionProjection f (P ⊗ Q) V
      (StructuredArrow.mk (Y := Opposite.op U) a.op)
      ((pushforwardTensor f P Q).val.app (Opposite.op V)
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
          (F := (toCommModules Y).obj ((pushforward f).obj P))
          (G := (toCommModules Y).obj ((pushforward f).obj Q))
          (Opposite.op V) x y)) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) (Opposite.op U)
      (pushforwardSectionProjection f P V
        (StructuredArrow.mk (Y := Opposite.op U) a.op) x)
      (pushforwardSectionProjection f Q V
        (StructuredArrow.mk (Y := Opposite.op U) a.op) y) := by
  exact pushforwardTensor_evaluation f P Q V a x y

set_option backward.isDefEq.respectTransparency false in
/-- Applying the inverse of the actual composition comparison after the
composite tensorator gives the tensor of the two successive projections.
The input sections are transported by the forward composition comparisons. -/
theorem pushforwardTensor_comp_inv_projection {Z : AlgebraicSpace S}
    (g : Y ⟶ Z) (P Q : X.Modules) (W : smallEtaleSite Z)
    {V : smallEtaleSite Y} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj V ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((pushforward f ⋙ pushforward g).obj P).val.obj (Opposite.op W))
    (y : ((pushforward f ⋙ pushforward g).obj Q).val.obj (Opposite.op W)) :
    pushforwardSectionProjection f (P ⊗ Q) V
      (StructuredArrow.mk (Y := Opposite.op U) b.op)
      (pushforwardSectionProjection g ((pushforward f).obj (P ⊗ Q)) W
        (StructuredArrow.mk (Y := Opposite.op V) a.op)
        (((pushforwardComp f g).inv.app (P ⊗ Q)).val.app (Opposite.op W)
          ((pushforwardTensor (f ≫ g) P Q).val.app (Opposite.op W)
            (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
              (F := (toCommModules Z).obj ((pushforward (f ≫ g)).obj P))
              (G := (toCommModules Z).obj ((pushforward (f ≫ g)).obj Q))
              (Opposite.op W)
              (((pushforwardComp f g).hom.app P).val.app (Opposite.op W) x)
              (((pushforwardComp f g).hom.app Q).val.app (Opposite.op W) y))))) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) (Opposite.op U)
      (pushforwardSectionProjection f P V
        (StructuredArrow.mk (Y := Opposite.op U) b.op)
        (pushforwardSectionProjection g ((pushforward f).obj P) W
          (StructuredArrow.mk (Y := Opposite.op V) a.op) x))
      (pushforwardSectionProjection f Q V
        (StructuredArrow.mk (Y := Opposite.op U) b.op)
        (pushforwardSectionProjection g ((pushforward f).obj Q) W
          (StructuredArrow.mk (Y := Opposite.op V) a.op) y)) := by
  rw [pushforwardComp_inv_projection, pushforwardTensor_projection,
    pushforwardComp_hom_projection, pushforwardComp_hom_projection]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 6000000 in
/-- The actual direct-image tensor comparison is compatible with composition. -/
theorem pushforwardTensor_comp {Z : AlgebraicSpace S}
    (g : Y ⟶ Z) (P Q : X.Modules) :
    pushforwardTensor g ((pushforward f).obj P) ((pushforward f).obj Q) ≫
        (pushforward g).map (pushforwardTensor f P Q) ≫
        (pushforwardComp f g).hom.app (P ⊗ Q) =
      ((pushforwardComp f g).hom.app P ⊗ₘ (pushforwardComp f g).hom.app Q) ≫
        pushforwardTensor (f ≫ g) P Q := by
  apply (cancel_mono ((pushforwardComp f g).inv.app (P ⊗ Q))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  apply (toCommModules Z).map_injective
  apply (cancel_epi ((commModulesEquivalence Z).unitIso.hom.app
    ((toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj P)) ⊗
      (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj Q))))).mp
  apply SheafOfModules.RingedSite.BilinearMap.tensorHom_ext
    (O := commStructureSheaf Z)
    (F := (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj P)))
    (G := (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj Q)))
    (H := (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj (P ⊗ Q))))
  intro W x y
  apply pushforwardSection_ext g ((pushforward f).obj (P ⊗ Q)) W.unop
  intro a
  apply pushforwardSection_ext f (P ⊗ Q) a.right.unop
  intro b
  simp only [Functor.map_comp, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    _root_.ModuleCat.comp_apply]
  let t := SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
    (F := (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj P)))
    (G := (toCommModules Z).obj ((pushforward g).obj ((pushforward f).obj Q))) W x y
  change pushforwardSectionProjection f (P ⊗ Q) a.right.unop b
      (pushforwardSectionProjection g ((pushforward f).obj (P ⊗ Q)) W.unop a
        (((pushforward g).map (pushforwardTensor f P Q)).val.app W
          ((pushforwardTensor g ((pushforward f).obj P) ((pushforward f).obj Q)).val.app W t))) =
    pushforwardSectionProjection f (P ⊗ Q) a.right.unop b
      (pushforwardSectionProjection g ((pushforward f).obj (P ⊗ Q)) W.unop a
        (((pushforwardComp f g).inv.app (P ⊗ Q)).val.app W
          ((pushforwardTensor (f ≫ g) P Q).val.app W
            (((pushforwardComp f g).hom.app P ⊗ₘ
              (pushforwardComp f g).hom.app Q).val.app W t))))
  have ht : (((pushforwardComp f g).hom.app P ⊗ₘ
      (pushforwardComp f g).hom.app Q).val.app W t) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
      (F := (toCommModules Z).obj ((pushforward (f ≫ g)).obj P))
      (G := (toCommModules Z).obj ((pushforward (f ≫ g)).obj Q)) W
      (((pushforwardComp f g).hom.app P).val.app W x)
      (((pushforwardComp f g).hom.app Q).val.app W y) :=
    SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Z)
      ((toCommModules Z).map ((pushforwardComp f g).hom.app P))
      ((toCommModules Z).map ((pushforwardComp f g).hom.app Q)) W x y
  rw [ht, pushforwardSectionProjection_map_actual]
  erw [pushforwardTensor_projection g ((pushforward f).obj P) ((pushforward f).obj Q)
    W.unop a.hom.unop x y]
  erw [pushforwardTensor_projection f P Q a.right.unop b.hom.unop
    (pushforwardSectionProjection g ((pushforward f).obj P) W.unop a x)
    (pushforwardSectionProjection g ((pushforward f).obj Q) W.unop a y)]
  exact (pushforwardTensor_comp_inv_projection f g P Q W.unop
    a.hom.unop b.hom.unop x y).symm

/-- The pullback tensor comparison is the adjunction transpose of the tensor of the units. -/
def pullbackTensor (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ⟶ (pullback f).obj M ⊗ (pullback f).obj N :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (((pullbackPushforwardAdjunction f).unit.app M ⊗ₘ
        (pullbackPushforwardAdjunction f).unit.app N) ≫
      pushforwardTensor f ((pullback f).obj M) ((pullback f).obj N))

/-- The specified comparison has exactly the prescribed adjunction transpose. -/
@[simp]
theorem pullbackTensor_adjunct (M N : Y.Modules) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackTensor f M N) =
      ((pullbackPushforwardAdjunction f).unit.app M ⊗ₘ
        (pullbackPushforwardAdjunction f).unit.app N) ≫
          pushforwardTensor f ((pullback f).obj M) ((pullback f).obj N) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

/-- Pullback in the commutative coefficient presentation, using the explicit
geometric-and-tensor model for the given structure map. -/
abbrev commutativePullback : commModules Y ⥤ commModules X :=
  MorphismOfTopoiIn.ModuleTensor.tensorModel (legacy f).toTopos
    (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap

/-- The explicit model is left adjoint to the existing commutative direct image.
The right comparison combines the specified coefficient and module carrier maps. -/
def commutativePullbackAdjunction : commutativePullback f ⊣ (legacy f).modulePushforward :=
  (MorphismOfTopoiIn.ModuleTensor.tensorModelAdjunction (legacy f).toTopos
    (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap).ofNatIsoRight
      (MorphismOfTopoiIn.ModuleTensor.tensorModelRightIso (legacy f).toTopos
        (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap ≪≫
          (legacy f).moduleRightComparison)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar-unit pure tensor calculation for the actual coefficient map.
This is a proof-valued definition: its proposition is inferred from the canonical
specialization to avoid re-elaborating the closed coefficient presentation. -/
def commutativeScalarUnit_tensorSection
    (M N : SheafOfModules.{u} (SheafOfModules.RingedSite.ringSheaf.{u + 1, u, u}
      (smallEtaleTopology X)
      (MorphismOfTopoiIn.ModuleTensor.coefficient.{u + 1, u, u + 1, u, u}
      (C₀ := smallEtaleSite Y) (J₀ := smallEtaleTopology Y)
      (C₁ := smallEtaleSite X) (J₁ := smallEtaleTopology X) (legacy f).toTopos (commStructureSheaf Y))))
    (U : (smallEtaleSite X)ᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :=
  SheafOfModules.TensorScalarExtension.Commutative.tensorIso_inv_unit_tensorSection.{u + 1, u, u}
    (C := smallEtaleSite X) (J := smallEtaleTopology X)
    (MorphismOfTopoiIn.ModuleTensor.coefficientMap.{u + 1, u, u + 1, u, u}
      (C₀ := smallEtaleSite Y) (J₀ := smallEtaleTopology Y)
      (C₁ := smallEtaleSite X) (J₁ := smallEtaleTopology X) (legacy f).toTopos
      (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap)
    M N U m n

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of pure tensor sections for the actual scalar units.
The inferred result is the equality supplied by `tensorSectionUnderlying_map`. -/
def commutativeScalarUnit_tensorSectionUnderlying_naturality
    (M N : SheafOfModules.{u} (SheafOfModules.RingedSite.ringSheaf.{u + 1, u, u}
      (smallEtaleTopology X)
      (MorphismOfTopoiIn.ModuleTensor.coefficient.{u + 1, u, u + 1, u, u}
      (C₀ := smallEtaleSite Y) (J₀ := smallEtaleTopology Y)
      (C₁ := smallEtaleSite X) (J₁ := smallEtaleTopology X) (legacy f).toTopos (commStructureSheaf Y)))) :=
  let O := MorphismOfTopoiIn.ModuleTensor.coefficient.{u + 1, u, u + 1, u, u}
      (C₀ := smallEtaleSite Y) (J₀ := smallEtaleTopology Y)
      (C₁ := smallEtaleSite X) (J₁ := smallEtaleTopology X) (legacy f).toTopos
    (commStructureSheaf Y)
  let a := MorphismOfTopoiIn.ModuleTensor.scalarAdjunction.{u + 1, u, u + 1, u, u}
      (C₀ := smallEtaleSite Y) (J₀ := smallEtaleTopology Y)
      (C₁ := smallEtaleSite X) (J₁ := smallEtaleTopology X) (legacy f).toTopos
    (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap
  tensorSectionUnderlying_map.{u} (Z := X) O (a.unit.app M) (a.unit.app N)

/-- The geometric bilinear comparison followed by scalar extension. Both arrows
are the maps of the general ringed-topos construction; their direction here is
tensor of pullbacks to pullback of the tensor. -/
def commutativePullbackTensorIso (M N : commModules Y) :
    (commutativePullback f).obj M ⊗ (commutativePullback f).obj N ≅
      (commutativePullback f).obj (M ⊗ N) :=
  SheafOfModules.TensorScalarExtension.Commutative.tensorIso
    (MorphismOfTopoiIn.ModuleTensor.coefficientMap (legacy f).toTopos
      (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap)
    ((MorphismOfTopoiIn.ModuleTensor.geometric (legacy f).toTopos
      (commStructureSheaf Y)).obj M)
    ((MorphismOfTopoiIn.ModuleTensor.geometric (legacy f).toTopos
      (commStructureSheaf Y)).obj N) ≪≫
    (MorphismOfTopoiIn.ModuleTensor.scalar (legacy f).toTopos
      (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap).mapIso
        (MorphismOfTopoiIn.ModuleTensor.geometricTensorIso (legacy f).toTopos
          (commStructureSheaf Y) M N)

/-- Geometric and scalar unit maps in the same model as the tensor comparison. -/
def commutativePullbackUnitIso :
    𝟙_ (commModules X) ≅ (commutativePullback f).obj (𝟙_ (commModules Y)) :=
  SheafOfModules.TensorScalarExtension.Commutative.unitIso
    (MorphismOfTopoiIn.ModuleTensor.coefficientMap (legacy f).toTopos
      (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap) ≪≫
    (MorphismOfTopoiIn.ModuleTensor.scalar (legacy f).toTopos
      (commStructureSheaf Y) (commStructureSheaf X) (legacy f).structureMap).mapIso
        (MorphismOfTopoiIn.ModuleTensor.geometricUnitIso (legacy f).toTopos
          (commStructureSheaf Y))

/-- The two coefficient equivalences transport the whole pullback functor. -/
def transportedPullback : Y.Modules ⥤ X.Modules :=
  toCommModules Y ⋙ commutativePullback f ⋙ ofCommModules X

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Its adjunction uses the actual equivalence units and the existing
commutative-presentation module adjunction. -/
def transportedPullbackAdjunction : transportedPullback f ⊣ transported f := by
  let a : commutativePullback f ⋙ ofCommModules X ⊣
      toCommModules X ⋙ (legacy f).modulePushforward :=
    (commutativePullbackAdjunction f).comp (commModulesEquivalence X).toAdjunction
  let b : toCommModules Y ⋙ (commutativePullback f ⋙ ofCommModules X) ⊣
      (toCommModules X ⋙ (legacy f).modulePushforward) ⋙ ofCommModules Y :=
    (commModulesEquivalence Y).symm.toAdjunction.comp a
  exact b.ofNatIsoRight
    (Functor.associator (toCommModules X) (legacy f).modulePushforward (ofCommModules Y))

/-- Normalize transport to the specified actual pullback by uniqueness of left
adjoints to the fixed pushforward. No object or isomorphism is an input. -/
def pullbackPresentationIso : pullback f ≅ transportedPullback f :=
  (pullbackPushforwardAdjunction f).leftAdjointUniq
    ((transportedPullbackAdjunction f).ofNatIsoRight (pushforwardIso f))

/-- The presentation comparison preserves the specified adjunction unit. -/
theorem pullbackPresentationIso_unit (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app M ≫
      (pushforward f).map ((pullbackPresentationIso f).hom.app M) =
        ((transportedPullbackAdjunction f).ofNatIsoRight (pushforwardIso f)).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/- The named adjunct calculation for the specified pullback tensor map. -/
@[simp]
theorem pullbackTensor_homEquiv (M N : Y.Modules) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackTensor f M N) =
      ((pullbackPushforwardAdjunction f).unit.app M ⊗ₘ
        (pullbackPushforwardAdjunction f).unit.app N) ≫
          pushforwardTensor f ((pullback f).obj M) ((pullback f).obj N) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _ |>.apply_symm_apply _

/- The transported tensor is recovered after cancelling the two presentation
   isomorphisms.  This keeps the coefficient-equivalence units explicit in
   `transportedTensor`, rather than identifying the two tensor structures. -/
@[reassoc]
theorem pushforwardTensor_transport (P Q : X.Modules) :
    ((pushforwardIso f).hom.app P ⊗ₘ (pushforwardIso f).hom.app Q) ≫
        pushforwardTensor f P Q =
      transportedTensor f P Q ≫ (pushforwardIso f).hom.app (P ⊗ Q) := by
  simp [pushforwardTensor]

set_option backward.isDefEq.respectTransparency false in
/- The hom-equivalence of the presentation isomorphism is the one induced by
   the transported adjunction and its right-side comparison. -/
theorem pullbackPresentationIso_homEquiv (M : Y.Modules)
    (N : X.Modules) (b : (transportedPullback f).obj M ⟶ N) :
    (pullbackPushforwardAdjunction f).homEquiv _ _
        ((pullbackPresentationIso f).hom.app M ≫ b) =
      (transportedPullbackAdjunction f).homEquiv _ _ b ≫
        (pushforwardIso f).hom.app N := by
  let a := pullbackPushforwardAdjunction f
  let t := transportedPullbackAdjunction f
  let t' := t.ofNatIsoRight (pushforwardIso f)
  change a.homEquiv _ _ ((a.leftAdjointUniq t').hom.app M ≫ b) =
    t.homEquiv _ _ b ≫ (pushforwardIso f).hom.app N
  rw [a.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app a t']
  rw [← Adjunction.homEquiv_ofNatIsoRight_apply]
  symm
  exact t'.homEquiv_unit M N b

/-- Tensor comparison on the transported pullback. The units of the coefficient
equivalences implement the transported tensor structures explicitly. -/
def transportedPullbackTensorIso (M N : Y.Modules) :
    (transportedPullback f).obj (M ⊗ N) ≅
      (transportedPullback f).obj M ⊗ (transportedPullback f).obj N :=
  (ofCommModules X).mapIso
    ((commutativePullback f).mapIso ((commModulesEquivalence Y).unitIso.app
        (((toCommModules Y).obj M) ⊗ ((toCommModules Y).obj N))).symm ≪≫
      (commutativePullbackTensorIso f ((toCommModules Y).obj M)
        ((toCommModules Y).obj N)).symm ≪≫
      tensorIso
        ((commModulesEquivalence X).unitIso.app
          ((commutativePullback f).obj ((toCommModules Y).obj M)))
        ((commModulesEquivalence X).unitIso.app
          ((commutativePullback f).obj ((toCommModules Y).obj N))))

/-- Transport the unit comparison, including the source coefficient-equivalence unit. -/
def transportedPullbackUnitIso :
    (transportedPullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  (ofCommModules X).mapIso
    ((commutativePullback f).mapIso
        ((commModulesEquivalence Y).unitIso.app (𝟙_ (commModules Y))).symm ≪≫
      (commutativePullbackUnitIso f).symm)

/-- The whole geometric-and-scalar tensor comparison on the actual module
pullback. This is constructed independently of `pullbackTensor`'s bijectivity;
identifying its forward arrow with that specified adjunct is a separate issue. -/
def geometricScalarTensorIso (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  (pullbackPresentationIso f).app (M ⊗ N) ≪≫
    transportedPullbackTensorIso f M N ≪≫
      tensorIso ((pullbackPresentationIso f).app M).symm
        ((pullbackPresentationIso f).app N).symm

/-- The unit analogue of the independent geometric/scalar tensor comparison. -/
def geometricScalarUnitIso : (pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  (pullbackPresentationIso f).app (𝟙_ Y.Modules) ≪≫ transportedPullbackUnitIso f

/-- The two explicit maps of the transported geometric/scalar construction are inverse. -/
@[simp]
theorem geometricScalarTensorIso_hom_inv (M N : Y.Modules) :
    (geometricScalarTensorIso f M N).hom ≫ (geometricScalarTensorIso f M N).inv = 𝟙 _ :=
  (geometricScalarTensorIso f M N).hom_inv_id

@[simp]
theorem geometricScalarTensorIso_inv_hom (M N : Y.Modules) :
    (geometricScalarTensorIso f M N).inv ≫ (geometricScalarTensorIso f M N).hom = 𝟙 _ :=
  (geometricScalarTensorIso f M N).inv_hom_id

/-- The explicit reverse map commutes with restriction of sections. -/
theorem geometricScalarTensorIso_inv_restrict (M N : Y.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (s : (((pullback f).obj M ⊗ (pullback f).obj N).val.obj U)) :
    ((pullback f).obj (M ⊗ N)).val.map i
        ((geometricScalarTensorIso f M N).inv.val.app U s) =
      (geometricScalarTensorIso f M N).inv.val.app V
        (((pullback f).obj M ⊗ (pullback f).obj N).val.map i s) :=
  (PresheafOfModules.naturality_apply (geometricScalarTensorIso f M N).inv.val i s).symm

/-! The remaining comparison is a calculation on sections.  We expose that
calculation separately so that the categorical equality below is obtained by
the actual extensionality principle for sheaf-module morphisms. -/

theorem tensorComparison_section_eq_geometric (M N : Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ)
    (s : (((pullback f).obj (M ⊗ N)).val.obj U)) :
    ((pullbackTensor f M N).val.app U).hom s =
      ((geometricScalarTensorIso f M N).hom.val.app U).hom s := sorry

theorem tensorComparison_eq_geometric (M N : Y.Modules) :
    pullbackTensor f M N = (geometricScalarTensorIso f M N).hom := by
  ext U s
  exact tensorComparison_section_eq_geometric f M N U s

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric inverse comparison has the actual bilinear mate of the
universal tensor pairing as its adjunction transpose. -/
theorem commutativeGeometricTensorIso_inv_mate (M N : commModules Y) :
    let t := (legacy f).toTopos
    let O := commStructureSheaf Y
    let G := MorphismOfTopoiIn.ModuleTensor.geometric t O
    (MorphismOfTopoiIn.ModuleTensor.geometricAdjunction t O).homEquiv _ _
        (MorphismOfTopoiIn.ModuleTensor.geometricTensorIso t O M N).inv =
      SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}
        (O := O) (F := M) (G := N)
        (MorphismOfTopoiIn.ModuleTensor.bilinearHomEquiv t O M N
          (G.obj M ⊗ G.obj N)
          (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}.symm (𝟙 _))) := by
  dsimp only
  exact (MorphismOfTopoiIn.ModuleTensor.geometricAdjunction
    (legacy f).toTopos (commStructureSheaf Y)).homEquiv _ _ |>.apply_symm_apply _

/-- The scalar inverse tensor comparison for the actual algebraic-space
coefficient map, with the two scalar units and restriction comparison explicit. -/
theorem commutativeScalarTensorIso_inv_mate (M N : commModules Y) :
    letI : (smallEtaleTopology Y).HasSheafCompose
      (forget₂ CommRingCat.{u} RingCat.{u}) := inferInstance
    letI : (smallEtaleTopology X).HasSheafCompose
      (forget₂ CommRingCat.{u} RingCat.{u}) := inferInstance
    letI : (smallEtaleTopology Y).HasSheafCompose (forget RingCat.{u}) := inferInstance
    letI : (smallEtaleTopology X).HasSheafCompose (forget RingCat.{u}) := inferInstance
    let t : MorphismOfTopoiIn.{u + 1, u + 1, u, u, u}
      (smallEtaleTopology Y) (smallEtaleTopology X) := (legacy f).toTopos
    let O := commStructureSheaf Y
    let T := commStructureSheaf X
    let α := (legacy f).structureMap
    let R := MorphismOfTopoiIn.ModuleTensor.coefficient t O
    let β := MorphismOfTopoiIn.ModuleTensor.coefficientMap t O T α
    let G := MorphismOfTopoiIn.ModuleTensor.geometric t O
    letI := SheafOfModules.RingedSite.moduleMonoidalCategory R
    letI := SheafOfModules.RingedSite.moduleMonoidalCategory T
    let a := SheafOfModules.TensorScalarExtension.adjunction
      (SheafOfModules.TensorScalarExtension.Commutative.scalarMap β)
      (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm (R := R))
      (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := T))
    a.homEquiv _ _
        (SheafOfModules.TensorScalarExtension.Commutative.tensorIso β
          (G.obj M) (G.obj N)).inv =
      (a.unit.app (G.obj M) ⊗ₘ a.unit.app (G.obj N)) ≫
        SheafOfModules.RingedSite.Restriction.tensorComparison β
          ((SheafOfModules.TensorScalarExtension.Commutative.scalarExtension β).obj (G.obj M))
          ((SheafOfModules.TensorScalarExtension.Commutative.scalarExtension β).obj (G.obj N)) := by
  dsimp only
  exact MorphismOfTopoiIn.ModuleTensor.scalarTensorIso_inv_mate
    (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
    (legacy f).structureMap M N

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual commutative adjunction unit retains both right comparisons. -/
theorem commutativePullbackAdjunction_unit (M : commModules Y) :
    let t := (legacy f).toTopos
    let O := commStructureSheaf Y
    let T := commStructureSheaf X
    let α := (legacy f).structureMap
    (commutativePullbackAdjunction f).unit.app M =
      (MorphismOfTopoiIn.ModuleTensor.geometricAdjunction t O).unit.app M ≫
        MorphismOfTopoiIn.ModuleTensor.geometricScalarUnit t O T α M ≫
        (MorphismOfTopoiIn.ModuleTensor.tensorModelRightIso t O T α).hom.app
          ((commutativePullback f).obj M) ≫
        (legacy f).moduleRightComparison.hom.app ((commutativePullback f).obj M) := by
  dsimp only
  change (MorphismOfTopoiIn.ModuleTensor.tensorModelAdjunction
      (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
      (legacy f).structureMap).unit.app M ≫ _ = _
  erw [MorphismOfTopoiIn.ModuleTensor.tensorModelAdjunction_unit
    (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
    (legacy f).structureMap M]
  simp only [Iso.trans_hom, Functor.whiskerLeft_app, NatTrans.comp_app, Category.assoc]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- Expansion of the actual inverse transpose into the geometric bilinear mate,
the scalar units and restriction comparison, and the two specified right comparisons. -/
theorem commutativePullbackTensorIso_inv_transpose (M N : commModules Y) :
    let t := (legacy f).toTopos
    let O := commStructureSheaf Y
    let T := commStructureSheaf X
    let α := (legacy f).structureMap
    let G := MorphismOfTopoiIn.ModuleTensor.geometric t O
    let β := MorphismOfTopoiIn.ModuleTensor.coefficientMap t O T α
    let a := MorphismOfTopoiIn.ModuleTensor.scalarAdjunction t O T α
    (commutativePullbackAdjunction f).homEquiv _ _
        (commutativePullbackTensorIso f M N).inv =
      SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}
        (O := O) (F := M) (G := N)
        (MorphismOfTopoiIn.ModuleTensor.bilinearHomEquiv t O M N
          (G.obj M ⊗ G.obj N)
          (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}.symm (𝟙 _))) ≫
      (MorphismOfTopoiIn.ModuleTensor.geometricRight t O).map
        ((a.unit.app (G.obj M) ⊗ₘ a.unit.app (G.obj N)) ≫
          SheafOfModules.RingedSite.Restriction.tensorComparison β
            ((commutativePullback f).obj M) ((commutativePullback f).obj N)) ≫
      (MorphismOfTopoiIn.ModuleTensor.tensorModelRightIso t O T α).hom.app
        ((commutativePullback f).obj M ⊗ (commutativePullback f).obj N) ≫
      (legacy f).moduleRightComparison.hom.app
        ((commutativePullback f).obj M ⊗ (commutativePullback f).obj N) := by
  dsimp only
  unfold commutativePullbackAdjunction
  erw [Adjunction.homEquiv_ofNatIsoRight_apply]
  change (MorphismOfTopoiIn.ModuleTensor.tensorModelAdjunction
      (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
      (legacy f).structureMap).homEquiv _ _
        (MorphismOfTopoiIn.ModuleTensor.tensorModelTensorIso
          (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
          (legacy f).structureMap M N).inv ≫ _ = _
  erw [MorphismOfTopoiIn.ModuleTensor.tensorModelTensorIso_inv_mate
    (legacy f).toTopos (commStructureSheaf Y) (commStructureSheaf X)
    (legacy f).structureMap M N]
  erw [commutativeGeometricTensorIso_inv_mate f M N,
    commutativeScalarTensorIso_inv_mate f M N]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    commutativePullback, MorphismOfTopoiIn.ModuleTensor.tensorModel, Functor.comp_obj,
    MorphismOfTopoiIn.ModuleTensor.scalarAdjunction]
  exact Eq.refl _

universe c₀ v₀ c₁ v₁ w₀

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric unit has the specified topos unit on its carrier. -/
private theorem geometricUnit_carrier
    {C₀ : Type c₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
    {C₁ : Type c₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
    [J₀.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
    [J₁.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
    [J₀.HasSheafCompose (forget RingCat.{w₀})]
    [J₁.HasSheafCompose (forget RingCat.{w₀})]
    (t : MorphismOfTopoiIn.{c₀, c₁, v₀, v₁, w₀} J₀ J₁)
    (O : Sheaf J₀ CommRingCat.{w₀}) (R : Sheaf J₁ CommRingCat.{w₀})
    (k : SheafOfModules.RingedSite.ringSheaf J₁ R ≅
      t.ringInverseImage.obj (SheafOfModules.RingedSite.ringSheaf J₀ O))
    (L : SheafOfModules.RingedSite.ringedSiteModuleCategory.{c₀, v₀, w₀, w₀} J₀ O) :
    let U₀ := Sheaf.InternalModule.ToInternal.underlying
      (SheafOfModules.RingedSite.ringSheaf J₀ O)
    let U₁ := Sheaf.InternalModule.ToInternal.underlying
      (SheafOfModules.RingedSite.ringSheaf J₁ R)
    let G := t.moduleInverseImage (SheafOfModules.RingedSite.ringSheaf J₀ O) ⋙
      SheafOfModules.restrictScalars k.hom
    let V := SheafOfModules.restrictScalars k.inv ⋙
      t.moduleRightOver (SheafOfModules.RingedSite.ringSheaf J₀ O)
    let A := (t.moduleAdjunction (SheafOfModules.RingedSite.ringSheaf J₀ O)).comp
      (SheafOfModules.ChangeOfRings.restrictScalarsEquivalence k.symm).toAdjunction
    let d : G ⋙ U₁ ≅ U₀ ⋙ t.inverseImage :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _
          (MorphismOfTopoiIn.ModuleTensor.restrictUnderlyingIso k.hom) ≪≫
        t.moduleInverseImageForgetIso (SheafOfModules.RingedSite.ringSheaf J₀ O)
    let e : V ⋙ U₀ ≅ U₁ ⋙ t.pushforward :=
      NatIso.ofComponents
        (fun M ↦ (t.moduleRightOverForgetIso
          (SheafOfModules.RingedSite.ringSheaf J₀ O)).app
            ((SheafOfModules.restrictScalars k.inv).obj M))
        (fun h ↦ (t.moduleRightOverForgetIso
          (SheafOfModules.RingedSite.ringSheaf J₀ O)).hom.naturality
            ((SheafOfModules.restrictScalars k.inv).map h))
    U₀.map (A.unit.app L) ≫ e.hom.app (G.obj L) =
      t.adjunction.homEquiv _ _ (d.inv.app L) := by
  dsimp only
  let U₀ := Sheaf.InternalModule.ToInternal.underlying
    (SheafOfModules.RingedSite.ringSheaf J₀ O)
  let G := t.moduleInverseImage (SheafOfModules.RingedSite.ringSheaf J₀ O) ⋙
    SheafOfModules.restrictScalars k.hom
  let A := (t.moduleAdjunction (SheafOfModules.RingedSite.ringSheaf J₀ O)).comp
    (SheafOfModules.ChangeOfRings.restrictScalarsEquivalence k.symm).toAdjunction
  have h : U₀.map (A.unit.app L) =
      t.adjunction.homEquiv _ _
        ((t.moduleInverseImageForgetIso
          (SheafOfModules.RingedSite.ringSheaf J₀ O)).inv.app L) ≫
      (t.moduleRightOverForgetIso (SheafOfModules.RingedSite.ringSheaf J₀ O)).inv.app
        ((SheafOfModules.restrictScalars k.inv).obj (G.obj L)) := by
    rw [← A.homEquiv_id L]
    dsimp only [A]
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply]
    unfold MorphismOfTopoiIn.moduleAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    dsimp only [MorphismOfTopoiIn.moduleHomEquiv, Equiv.coe_fn_mk]
    rw [Adjunction.homEquiv_unit]
    ext W x
    rfl
  change U₀.map (A.unit.app L) ≫ _ = _
  rw [h]
  dsimp only [G]
  simp only [MorphismOfTopoiIn.ModuleTensor.restrictUnderlyingIso,
    Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Iso.refl_inv,
    Functor.associator_inv_app, Functor.whiskerLeft_app, NatTrans.id_app,
    NatIso.ofComponents_hom_app, Iso.app_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  erw [Iso.inv_hom_id_app, Category.comp_id, Category.comp_id]
  rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The requested inverse comparison transpose in the commutative presentation. -/
theorem commutativePullbackTensorIso_inv_mate (M N : commModules Y) :
    (commutativePullbackAdjunction f).homEquiv _ _
        (commutativePullbackTensorIso f M N).inv =
      ((commutativePullbackAdjunction f).unit.app M ⊗ₘ
        (commutativePullbackAdjunction f).unit.app N) ≫
      modulePushforward_tensorComparison f (A := commStructureSheaf Y)
        (B := commStructureSheaf X) (structureSheafMap f)
        ((commutativePullback f).obj M) ((commutativePullback f).obj N) := by
  let t : MorphismOfTopoiIn.{u + 1, u + 1, u, u, u}
      (smallEtaleTopology Y) (smallEtaleTopology X) := (legacy f).toTopos
  let O := commStructureSheaf Y
  let T := commStructureSheaf X
  letI := SheafOfModules.RingedSite.moduleMonoidalCategory O
  let G := MorphismOfTopoiIn.ModuleTensor.geometric.{u + 1, u, u + 1, u, u} t O
  let R := MorphismOfTopoiIn.ModuleTensor.coefficient.{u + 1, u, u + 1, u, u} t O
  letI := SheafOfModules.RingedSite.moduleMonoidalCategory R
  letI := SheafOfModules.RingedSite.moduleMonoidalCategory T
  let β := MorphismOfTopoiIn.ModuleTensor.coefficientMap.{u + 1, u, u + 1, u, u} t O T (legacy f).structureMap
  let a := MorphismOfTopoiIn.ModuleTensor.scalarAdjunction.{u + 1, u, u + 1, u, u} t O T (legacy f).structureMap
  let V := MorphismOfTopoiIn.ModuleTensor.geometricRight.{u + 1, u, u + 1, u, u} t O
  let U₀ := Sheaf.InternalModule.ToInternal.underlying (SheafOfModules.RingedSite.ringSheaf.{u + 1, u, u} (smallEtaleTopology Y) O)
  let U₁ := Sheaf.InternalModule.ToInternal.underlying (SheafOfModules.RingedSite.ringSheaf.{u + 1, u, u} (smallEtaleTopology X) R)
  let c := ModulePushforward.forgetIso (legacy f)
  let e := MorphismOfTopoiIn.ModuleTensor.geometricRightForgetIso.{u + 1, u, u + 1, u, u} t O
  let d := MorphismOfTopoiIn.ModuleTensor.geometricForgetIso.{u + 1, u, u + 1, u, u} t O
  let s := a.homEquiv _ _
    (SheafOfModules.TensorScalarExtension.Commutative.tensorIso β (G.obj M) (G.obj N)).inv
  let P := (commutativePullback f).obj M
  let Q := (commutativePullback f).obj N
  have hr₁ (H : commModules X) :=
    RingedSite.ToposHom.moduleRightComparison_hom_forget (legacy f) H
  have hr₂ (H : commModules X) :=
    MorphismOfTopoiIn.ModuleTensor.tensorModelRightIso_hom_forget.{u + 1, u, u + 1, u, u}
      t O T (legacy f).structureMap H
  have hr₃ (H : commModules X) := congrArg Iso.hom
    (RingedSite.ToposHom.moduleRightCompositeForgetIso_app (legacy f) H)
  have hr₄ (H : commModules X) := congrArg Iso.hom
    (MorphismOfTopoiIn.ModuleTensor.scalarRightForgetIso_app.{u + 1, u, u + 1, u, u}
      t O T (legacy f).structureMap H)
  dsimp only [Iso.app] at hr₃ hr₄
  have hg (L : commModules Y) := geometricUnit_carrier t O R
    (MorphismOfTopoiIn.ModuleTensor.coefficientIso t O) L
  have hu (L : commModules Y) :
      U₀.map ((commutativePullbackAdjunction f).unit.app L) ≫
        c.hom.app ((commutativePullback f).obj L) =
      t.adjunction.homEquiv _ _
        (d.inv.app L ≫ U₁.map (a.unit.app (G.obj L))) := by
    rw [commutativePullbackAdjunction_unit]
    simp only [Functor.map_comp, Category.assoc]
    rw [hr₁, hr₃, ← hr₄, hr₂]
    dsimp only [MorphismOfTopoiIn.ModuleTensor.geometricScalarUnit,
      MorphismOfTopoiIn.ModuleTensor.scalarUnit,
      MorphismOfTopoiIn.ModuleTensor.tensorModelRightForgetIso, NatIso.ofComponents, Iso.app]
    have hn := e.hom.naturality (a.unit.app (G.obj L))
    dsimp only [Functor.comp_map] at hn
    erw [hn]
    erw [← Category.assoc, hg L]
    exact (t.adjunction.homEquiv_naturality_right _ _).symm
  have hs : tensorSectionUnderlying R (G.obj M) (G.obj N) ≫ U₁.map s =
      (U₁.map (a.unit.app (G.obj M)) ⊗ₘ U₁.map (a.unit.app (G.obj N))) ≫
        tensorSectionUnderlying T P Q := by
    as_aux_lemma =>
      dsimp only [s]
      rw [Adjunction.homEquiv_unit]
      ext W ⟨x, y⟩
      exact SheafOfModules.TensorScalarExtension.Commutative.tensorIso_inv_unit_tensorSection.{u + 1, u, u}
        β (G.obj M) (G.obj N) W x y
  let b := MorphismOfTopoiIn.ModuleTensor.bilinearHomEquiv.{u + 1, u, u + 1, u, u} t O M N
    (G.obj M ⊗ G.obj N)
    (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}.symm (𝟙 _))
  have hb : tensorSectionUnderlying O M N ≫
      U₀.map (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u} b) =
      t.adjunction.homEquiv _ _
        (CategoryTheory.CartesianMonoidalCategory.prodComparison t.inverseImage
          (U₀.obj M) (U₀.obj N) ≫ (d.inv.app M ⊗ₘ d.inv.app N) ≫
            tensorSectionUnderlying R (G.obj M) (G.obj N)) ≫
        e.inv.app (G.obj M ⊗ G.obj N) := by
    as_aux_lemma =>
      have h := MorphismOfTopoiIn.ModuleTensor.bilinearMate_underlyingHom.{u + 1, u, u + 1, u, u} t O M N
        (G.obj M ⊗ G.obj N)
        (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}.symm (𝟙 _))
      have hi : (SheafOfModules.RingedSite.BilinearMap.homEquiv.{u + 1, u, u}.symm
          (𝟙 (G.obj M ⊗ G.obj N))).underlyingHom =
          tensorSectionUnderlying R (G.obj M) (G.obj N) := by
        ext W ⟨x, y⟩
        exact SheafOfModules.RingedSite.BilinearMap.ofHom_app (𝟙 _) W x y
      rw [hi] at h
      rw [← h]
      ext W ⟨x, y⟩
      exact SheafOfModules.RingedSite.BilinearMap.hom_tensorSection b W x y
  have hleft : tensorSectionUnderlying O M N ≫
      U₀.map ((commutativePullbackAdjunction f).homEquiv _ _
        (commutativePullbackTensorIso f M N).inv) ≫ c.hom.app (P ⊗ Q) =
      t.adjunction.homEquiv _ _
        (CategoryTheory.CartesianMonoidalCategory.prodComparison t.inverseImage
          (U₀.obj M) (U₀.obj N) ≫
          ((d.inv.app M ≫ U₁.map (a.unit.app (G.obj M))) ⊗ₘ
            (d.inv.app N ≫ U₁.map (a.unit.app (G.obj N)))) ≫
          tensorSectionUnderlying T P Q) := by
    rw [commutativePullbackTensorIso_inv_transpose]
    erw [← commutativeScalarTensorIso_inv_mate f M N]
    simp only [Functor.map_comp, Category.assoc]
    rw [hr₁, hr₃, ← hr₄, hr₂]
    dsimp only [MorphismOfTopoiIn.ModuleTensor.tensorModelRightForgetIso,
      NatIso.ofComponents, Iso.app]
    rw [← Category.assoc, ← Category.assoc, hb]
    simp only [Category.assoc]
    have hn := e.hom.naturality s
    dsimp only [Functor.comp_map] at hn
    erw [hn]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    erw [Category.comp_id, ← t.adjunction.homEquiv_naturality_right]
    simp only [Category.assoc]
    rw [hs]
    simp only [← Category.assoc, tensorHom_comp_tensorHom]
    rfl
  let k := ((commutativePullbackAdjunction f).unit.app M ⊗ₘ
    (commutativePullbackAdjunction f).unit.app N) ≫
    modulePushforward_tensorComparison f (A := O) (B := T) (structureSheafMap f) P Q
  have hright : tensorSectionUnderlying O M N ≫
      U₀.map k ≫
        c.hom.app (P ⊗ Q) =
      t.adjunction.homEquiv _ _
        (CategoryTheory.CartesianMonoidalCategory.prodComparison t.inverseImage
          (U₀.obj M) (U₀.obj N) ≫
          ((d.inv.app M ≫ U₁.map (a.unit.app (G.obj M))) ⊗ₘ
            (d.inv.app N ≫ U₁.map (a.unit.app (G.obj N)))) ≫
          tensorSectionUnderlying T P Q) := by
    dsimp only [k]
    simp only [Functor.map_comp, ← Category.assoc]
    erw [← tensorSectionUnderlying_map O
      ((commutativePullbackAdjunction f).unit.app M)
      ((commutativePullbackAdjunction f).unit.app N)]
    have hc := modulePushforward_tensorComparison_bilinear_underlying_eq f (A := O) (B := T)
      (structureSheafMap f) P Q
    have hc' : tensorSectionUnderlying O ((legacy f).modulePushforward.obj P)
        ((legacy f).modulePushforward.obj Q) ≫
        U₀.map (modulePushforward_tensorComparison f (A := O) (B := T) (structureSheafMap f) P Q) =
        (c.hom.app P ⊗ₘ c.hom.app Q) ≫ typePushforward_prodLax f _ _ ≫
          (typePushforward f).map (tensorSectionUnderlying T P Q) ≫ c.inv.app (P ⊗ Q) := by
      as_aux_lemma =>
        rw [← hc]
        ext W ⟨x, y⟩
        exact (SheafOfModules.RingedSite.BilinearMap.ofHom_app
          (modulePushforward_tensorComparison f (A := O) (B := T)
            (structureSheafMap f) P Q) W x y).symm
    simp only [Category.assoc]
    rw [← Category.assoc _ _ (c.hom.app (P ⊗ Q))]
    erw [hc']
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc]
    erw [tensorHom_comp_tensorHom, hu M, hu N]
    have hm := typePushforward_prodLax_mate f (U₀.obj M) (U₀.obj N) _ _
      (d.inv.app M ≫ U₁.map (a.unit.app (G.obj M)))
      (d.inv.app N ≫ U₁.map (a.unit.app (G.obj N)))
    erw [← hm]
    exact (t.adjunction.homEquiv_naturality_right _ _).symm
  have h := hleft.trans hright.symm
  simp only [← Category.assoc] at h
  have h' := (cancel_mono (c.hom.app (P ⊗ Q))).mp h
  apply SheafOfModules.RingedSite.BilinearMap.tensorHom_ext (O := O)
    (F := M) (G := N) (H := (legacy f).modulePushforward.obj (P ⊗ Q))
  intro W x y
  exact congrArg (fun k ↦ k.hom.app W (x, y)) h'

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a commutative-coefficient adjunct through the two coefficient
equivalences. The target equivalence contributes its unit, and the source
equivalence contributes its inverse counit. -/
theorem transportedPullbackAdjunction_homEquiv_map (M : Y.Modules)
    (R : commModules X)
    (b : (commutativePullback f).obj ((toCommModules Y).obj M) ⟶ R) :
    (transportedPullbackAdjunction f).homEquiv _ _ ((ofCommModules X).map b) =
      (commModulesEquivalence Y).counitIso.inv.app M ≫
        (ofCommModules Y).map
          ((commutativePullbackAdjunction f).homEquiv _ _ b ≫
            (legacy f).modulePushforward.map
              ((commModulesEquivalence X).unitIso.hom.app R)) := by
  unfold transportedPullbackAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  change (commModulesEquivalence Y).counitIso.inv.app M ≫
      (ofCommModules Y).map
        ((commutativePullbackAdjunction f).homEquiv _ _
          ((commModulesEquivalence X).unitIso.hom.app _ ≫
            (toCommModules X).map ((ofCommModules X).map b))) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply congrArg (fun c ↦ (commModulesEquivalence Y).counitIso.inv.app M ≫
    (ofCommModules Y).map c)
  calc
    _ = (commutativePullbackAdjunction f).homEquiv ((toCommModules Y).obj M)
        ((toCommModules X).obj ((ofCommModules X).obj R))
        (b ≫ (commModulesEquivalence X).unitIso.hom.app R) :=
      congrArg
        (fun c : (commutativePullback f).obj ((toCommModules Y).obj M) ⟶
            (toCommModules X).obj ((ofCommModules X).obj R) ↦
          (commutativePullbackAdjunction f).homEquiv ((toCommModules Y).obj M)
            ((toCommModules X).obj ((ofCommModules X).obj R)) c)
        ((commModulesEquivalence X).unitIso.hom.naturality b).symm
    _ = _ := (commutativePullbackAdjunction f).homEquiv_naturality_right b
      ((commModulesEquivalence X).unitIso.hom.app R)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of the transported adjunction retains both coefficient comparisons. -/
theorem transportedPullbackAdjunction_unit (M : Y.Modules) :
    (transportedPullbackAdjunction f).unit.app M =
      (commModulesEquivalence Y).counitIso.inv.app M ≫
        (ofCommModules Y).map
          ((commutativePullbackAdjunction f).unit.app ((toCommModules Y).obj M) ≫
            (legacy f).modulePushforward.map
              ((commModulesEquivalence X).unitIso.hom.app
                ((commutativePullback f).obj ((toCommModules Y).obj M)))) := by
  have h := transportedPullbackAdjunction_homEquiv_map f M
      ((commutativePullback f).obj ((toCommModules Y).obj M)) (𝟙 _)
  erw [CategoryTheory.Functor.map_id, Adjunction.homEquiv_id,
    Adjunction.homEquiv_id] at h
  exact h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient-transport part of the tensor adjunct calculation. This formula
keeps the commutative tensor adjunct unevaluated, so it does not depend on the
separate geometric/scalar mate theorem. -/
theorem transportedPullbackTensorIso_homEquiv_coefficients (M N : Y.Modules) :
    (transportedPullbackAdjunction f).homEquiv _ _
        (transportedPullbackTensorIso f M N).hom =
      (ofCommModules Y).map
        ((commutativePullbackAdjunction f).homEquiv _ _
            (commutativePullbackTensorIso f ((toCommModules Y).obj M)
              ((toCommModules Y).obj N)).inv ≫
          (legacy f).modulePushforward.map
            ((((commModulesEquivalence X).unitIso.hom.app
                ((commutativePullback f).obj ((toCommModules Y).obj M))) ⊗ₘ
              ((commModulesEquivalence X).unitIso.hom.app
                ((commutativePullback f).obj ((toCommModules Y).obj N)))) ≫
              (commModulesEquivalence X).unitIso.hom.app _)) := by
  change (transportedPullbackAdjunction f).homEquiv _ _
      ((ofCommModules X).map _) = _
  rw [transportedPullbackAdjunction_homEquiv_map]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, tensorIso_hom]
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc]
  change ((commModulesEquivalence Y).counitIso.inv.app
      ((ofCommModules Y).obj _) ≫
    (ofCommModules Y).map ((commModulesEquivalence Y).unitIso.inv.app _)) ≫ _ = _
  rw [(commModulesEquivalence Y).counitIso_functor_comp]
  exact Category.id_comp _

end AlgebraicGeometry.AlgebraicSpace.Modules.DirectTensorComparison


namespace AlgebraicGeometry.AlgebraicSpace.Modules.DirectTensorComparison.ScalarStage

open SheafOfModules.RingedSite hiding moduleTensor

set_option backward.isDefEq.respectTransparency false

universe c v w
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R T : Sheaf J CommRingCat.{w}} (α : R ⟶ T)

/-- The given coefficient map on the underlying ring sheaves. -/
abbrev coefficientMap : ringSheaf J R ⟶ ringSheaf J T :=
  ⟨PresheafOfModules.SameSiteTensorExtension.ringMap α.hom⟩

/-- The existing explicit scalar-extension owner, including its two pure-tensor rules. -/
abbrev presheafExtension := PresheafOfModules.SameSiteTensorExtension.functor α.hom

/-- Sheafification over the target coefficient sheaf. -/
abbrev targetSheafification :=
  PresheafOfModules.sheafification (𝟙 (ringSheaf J T).obj)

/-- Sheafification of the extended pointwise tensor compares with the actual tensor
of the two separately sheafified extensions. Both arrows come from the specified
sectionwise base-change maps and the canonical monoidal localization. -/
def sheafifiedTensorIso
    (M N : PresheafOfModules.{w} (ringSheaf J R).obj) :
    (targetSheafification (T := T)).obj ((presheafExtension α).obj (tensorObj M N)) ≅
      tensorObj ((targetSheafification (T := T)).obj ((presheafExtension α).obj M))
        ((targetSheafification (T := T)).obj ((presheafExtension α).obj N)) :=
  (targetSheafification (T := T)).mapIso
      (PresheafOfModules.SameSiteTensorExtension.tensorIso α.hom M N).symm ≪≫
    (Functor.Monoidal.μIso (targetSheafification (T := T))
      ((presheafExtension α).obj M) ((presheafExtension α).obj N)).symm

/-- Compatibility with the sheafification unit on every representative, before the
canonical comparison from the sheafified pointwise tensor to the sheaf tensor. -/
theorem sheafifiedTensorIso_hom_unit
    (M N : PresheafOfModules.{w} (ringSheaf J R).obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
        ((presheafExtension α).obj (tensorObj M N)) ≫
      (sheafifiedTensorIso α M N).hom.val =
    (PresheafOfModules.SameSiteTensorExtension.tensorIso α.hom M N).inv ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
        (tensorObj ((presheafExtension α).obj M) ((presheafExtension α).obj N)) ≫
      (Functor.Monoidal.μIso (targetSheafification (T := T))
        ((presheafExtension α).obj M) ((presheafExtension α).obj N)).inv.val := by
  ext U t
  have h := congrArg (fun k ↦ k.app U t)
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J T).obj)).unit.naturality
        (PresheafOfModules.SameSiteTensorExtension.tensorIso α.hom M N).inv)
  exact congrArg ((Functor.Monoidal.μIso (targetSheafification (T := T))
    ((presheafExtension α).obj M) ((presheafExtension α).obj N)).inv.val.app U) h.symm

/-- Naturality in both presheaf factors is inherited from the specified
sectionwise base-change core and canonical monoidal sheafification. -/
theorem sheafifiedTensorIso_naturality
    {M M' N N' : PresheafOfModules.{w} (ringSheaf J R).obj}
    (f : M ⟶ M') (g : N ⟶ N') :
    (targetSheafification (T := T)).map ((presheafExtension α).map (f ⊗ₘ g)) ≫
        (sheafifiedTensorIso α M' N').hom =
      (sheafifiedTensorIso α M N).hom ≫
        ((targetSheafification (T := T)).map ((presheafExtension α).map f) ⊗ₘ
          (targetSheafification (T := T)).map ((presheafExtension α).map g)) := by
  letI : (presheafExtension α).Monoidal :=
    (PresheafOfModules.SameSiteTensorExtension.coreMonoidal α.hom).toMonoidal
  letI : (targetSheafification (T := T)).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal T
  letI : (presheafExtension α ⋙ targetSheafification (T := T)).OplaxMonoidal :=
    Functor.OplaxMonoidal.comp _ _
  exact (Functor.OplaxMonoidal.δ_natural
    (presheafExtension α ⋙ targetSheafification (T := T)) f g).symm

/-- The tensor/sheafification model of scalar extension is compared to the actual
scalar-extension functor used by ringed-topos module pullback. The comparison is
normalized by the two implemented adjunctions. -/
def extensionIso
    [(SheafOfModules.restrictScalars
      (coefficientMap α)).IsRightAdjoint] :
    SheafOfModules.forget (ringSheaf J R) ⋙ presheafExtension α ⋙
        targetSheafification (T := T) ≅
      SheafOfModules.ChangeOfRings.extendScalars
        (coefficientMap α) :=
  SheafOfModules.ChangeOfRings.extendScalarsIso _
    (SheafOfModules.TensorScalarExtension.adjunction
      (coefficientMap α)
      (fun U x y ↦ @mul_comm (R.obj.obj U) _ x y)
      (fun U x y ↦ @mul_comm (T.obj.obj U) _ x y))

/-- The target of the sheafified comparison consists of the actual scalar-extended
modules, rather than a second pair of raw module presheaves. -/
def actualScalarTensorIso
    [(SheafOfModules.restrictScalars
      (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (targetSheafification (T := T)).obj
        ((presheafExtension α).obj (tensorObj M.val N.val)) ≅
      tensorObj ((SheafOfModules.ChangeOfRings.extendScalars
        (coefficientMap α)).obj M)
      ((SheafOfModules.ChangeOfRings.extendScalars
        (coefficientMap α)).obj N) :=
  sheafifiedTensorIso α M.val N.val ≪≫
    tensorIso ((extensionIso α).app M) ((extensionIso α).app N)

/-- Ordinary sheafification, with the redundant identity restriction removed. -/
def ordinarySheafificationAdjunction :
    targetSheafification (T := R) ⊣ SheafOfModules.forget (ringSheaf J R) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J R).obj)).ofNatIsoRight
    (Functor.isoWhiskerLeft (SheafOfModules.forget (ringSheaf J R))
      (PresheafOfModules.Restriction.idIso (ringSheaf J R).obj).symm ≪≫
        (SheafOfModules.forget (ringSheaf J R)).rightUnitor)

/-- Sheafify first and then extend coefficients: its right adjoint is the same
forgetful restriction as for sectionwise extension followed by sheafification. -/
def sheafThenExtensionAdjunction
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint] :
    targetSheafification (T := R) ⋙
        SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α) ⊣
      SheafOfModules.forget (ringSheaf J T) ⋙
        PresheafOfModules.restrictScalars (coefficientMap α).hom :=
  (ordinarySheafificationAdjunction (R := R)).comp
    (SheafOfModules.ChangeOfRings.extendRestrictAdjunction (coefficientMap α))

/-- Coefficient extension commutes with sheafification. Both arrows are the
implemented adjunction transposes of the units; no invertibility witness is assumed. -/
def extensionSheafificationIso
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint] :
    presheafExtension α ⋙ targetSheafification (T := T) ≅
      targetSheafification (T := R) ⋙
        SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α) :=
  (PresheafOfModules.sheafificationExtensionAdjunction (J := J) α.hom).leftAdjointUniq
    (sheafThenExtensionAdjunction α)

/-- This interchange is normalized by the adjunction units on all representatives. -/
theorem extensionSheafificationIso_unit
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (P : PresheafOfModules.{w} (ringSheaf J R).obj) :
    (PresheafOfModules.sheafificationExtensionAdjunction (J := J) α.hom).unit.app P ≫
      (SheafOfModules.forget (ringSheaf J T) ⋙
        PresheafOfModules.restrictScalars (coefficientMap α).hom).map
          ((extensionSheafificationIso α).hom.app P) =
      (sheafThenExtensionAdjunction α).unit.app P :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ P

/-- The sheafification of the pointwise tensor is the actual sheaf tensor.
The counits insert the two original sheaves in the canonical monoidal comparison. -/
def sourceTensorIso (M N : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (targetSheafification (T := R)).obj (tensorObj M.val N.val) ≅ tensorObj M N :=
  (Functor.Monoidal.μIso (targetSheafification (T := R)) M.val N.val).symm ≪≫
    tensorIso
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf J R).obj)).counit.app M))
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf J R).obj)).counit.app N))

/-- The source-side comparison lands in extension of the actual sheaf tensor. -/
def scalarTensorSourceIso
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (targetSheafification (T := T)).obj
        ((presheafExtension α).obj (tensorObj M.val N.val)) ≅
      (SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α)).obj (tensorObj M N) :=
  (extensionSheafificationIso α).app (tensorObj M.val N.val) ≪≫
    (SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α)).mapIso
      (sourceTensorIso M N)

/-- Extension of scalars compares the actual sheaf tensors on both sides. -/
def scalarTensorIso
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α)).obj (tensorObj M N) ≅
      tensorObj ((SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α)).obj M)
        ((SheafOfModules.ChangeOfRings.extendScalars (coefficientMap α)).obj N) :=
  (scalarTensorSourceIso α M N).symm ≪≫ actualScalarTensorIso α M N

/-- The new source identification recovers the previously implemented comparison. -/
@[reassoc]
theorem scalarTensorIso_source
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (scalarTensorSourceIso α M N).hom ≫ (scalarTensorIso α M N).hom =
      (actualScalarTensorIso α M N).hom := by
  simp [scalarTensorIso]

/-- The comparison to the actual scalar-extension functor preserves its specified unit. -/
theorem extensionIso_unit
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M : ringedSiteModuleCategory.{c, v, w, w} J R) :
    (SheafOfModules.TensorScalarExtension.adjunction (coefficientMap α)
      (fun U x y ↦ @mul_comm (R.obj.obj U) _ x y)
      (fun U x y ↦ @mul_comm (T.obj.obj U) _ x y)).unit.app M ≫
      (SheafOfModules.restrictScalars (coefficientMap α)).map
        ((extensionIso α).hom.app M) =
      (SheafOfModules.ChangeOfRings.extendRestrictAdjunction (coefficientMap α)).unit.app M :=
  SheafOfModules.ChangeOfRings.extendScalarsIso_unit_hom_app _ _ M

open scoped TensorProduct

/-- On pure tensor representatives the comparison to actual scalar extension
distributes `1` to the two factors, then applies the canonical sheaf tensor map. -/
theorem actualScalarTensorIso_hom_one_tmul
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c, v, w, w} J R)
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    letI := (α.hom.app U).hom.toAlgebra
    (actualScalarTensorIso α M N).hom.val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
        ((presheafExtension α).obj (tensorObj M.val N.val))).app U
          ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n))) =
    (tensorIso ((extensionIso α).app M) ((extensionIso α).app N)).hom.val.app U
      ((Functor.Monoidal.μIso (targetSheafification (T := T))
        ((presheafExtension α).obj M.val) ((presheafExtension α).obj N.val)).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
          (tensorObj ((presheafExtension α).obj M.val) ((presheafExtension α).obj N.val))).app U
            (((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] m) ⊗ₜ[T.obj.obj U]
              ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] n)))) := by
  letI := (α.hom.app U).hom.toAlgebra
  have h := congrArg (fun k ↦ k.app U
    ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n)))
      (sheafifiedTensorIso_hom_unit α M.val N.val)
  exact congrArg
    ((tensorIso ((extensionIso α).app M) ((extensionIso α).app N)).hom.val.app U) h

/-- The same representative formula on extension of the actual source sheaf tensor. -/
theorem scalarTensorIso_hom_one_tmul
    [(SheafOfModules.restrictScalars (coefficientMap α)).IsRightAdjoint]
    (M N : ringedSiteModuleCategory.{c,v,w,w} J R)
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    letI := (α.hom.app U).hom.toAlgebra
    (scalarTensorIso α M N).hom.val.app U
      ((scalarTensorSourceIso α M N).hom.val.app U (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
        ((presheafExtension α).obj (tensorObj M.val N.val))).app U
          ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n)))) =
    (tensorIso ((extensionIso α).app M) ((extensionIso α).app N)).hom.val.app U
      ((Functor.Monoidal.μIso (targetSheafification (T := T))
        ((presheafExtension α).obj M.val) ((presheafExtension α).obj N.val)).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
          (tensorObj ((presheafExtension α).obj M.val) ((presheafExtension α).obj N.val))).app U
            (((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] m) ⊗ₜ[T.obj.obj U]
              ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] n)))) := by
  letI := (α.hom.app U).hom.toAlgebra
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.val.app U) (scalarTensorIso_source α M N))
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J T).obj)).unit.app
        ((presheafExtension α).obj (tensorObj M.val N.val))).app U
          ((1 : T.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n)))
  exact h.trans (actualScalarTensorIso_hom_one_tmul α M N U m n)

end AlgebraicGeometry.AlgebraicSpace.Modules.DirectTensorComparison.ScalarStage
