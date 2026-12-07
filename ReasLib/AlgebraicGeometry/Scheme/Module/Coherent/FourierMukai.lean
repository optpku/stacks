module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ProRealization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Linearity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FourierMukai.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.Naturality

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of k)) (y : Y ⟶ Spec (CommRingCat.of k))

section

variable [IsNoetherian X]
variable [QuasiCompact (Limits.pullback.snd x y)] [QuasiSeparated (Limits.pullback.snd x y)]

/-- The underlying ringed-space functor obtained by restricting the
quasicoherent Fourier--Mukai functor to coherent modules. -/
noncomputable def restrictFourierMukaiUnderlying (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] :
    RingedSpace.Coh X.toRingedSpace ⥤ Y.toRingedSpace.Modules :=
  coherentToQCoh X ⋙
    Scheme.QCoh.fourierMukai x y (IsCoherentFourierMukaiKernel.toQCoh x y K) ⋙
      Scheme.QCoh.inclusion Y ⋙ Scheme.Modules.toRingedSpace Y

/-- The Fourier--Mukai functor associated to a coherent kernel flat over the
source with support finite over the target sends coherent modules to coherent modules. -/
instance restrictFourierMukaiUnderlying_obj_isCoherent
    (K : (Limits.pullback x y).Modules) [IsCoherentFourierMukaiKernel x y K]
    (F : RingedSpace.Coh X.toRingedSpace) :
    SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf
      ((restrictFourierMukaiUnderlying x y K).obj F) := sorry

/-- The Fourier--Mukai functor restricted to coherent modules. -/
noncomputable def restrictFourierMukai (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] :
    RingedSpace.Coh X.toRingedSpace ⥤ RingedSpace.Coh Y.toRingedSpace :=
  (SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf).lift
    (restrictFourierMukaiUnderlying x y K)
    (fun F ↦ restrictFourierMukaiUnderlying_obj_isCoherent x y K F)

/-- The underlying object of `restrictFourierMukai` is obtained from the
quasicoherent Fourier--Mukai functor. -/
theorem restrictFourierMukai_obj (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] (F : RingedSpace.Coh X.toRingedSpace) :
    ((restrictFourierMukai x y K).obj F).obj =
      (Scheme.Modules.toRingedSpace Y).obj
        ((Scheme.QCoh.inclusion Y).obj
          ((Scheme.QCoh.fourierMukai x y
              (IsCoherentFourierMukaiKernel.toQCoh x y K)).obj
        ((coherentToQCoh X).obj F))) := rfl

/-- The Fourier--Mukai functor restricted to coherent modules is `k`-linear. -/
instance instLinearOverCoh_restrictFourierMukai (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] :
    LinearOverCoh x y (restrictFourierMukai x y K) := by
  letI : Linear k (Scheme.QCoh X) := Scheme.QCoh.baseLinear x
  letI : Linear k (Scheme.QCoh Y) := Scheme.QCoh.baseLinear y
  have hlin : Scheme.QCoh.LinearOver x y (Scheme.QCoh.fourierMukai x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)) :=
    Scheme.QCoh.fourierMukaiFunctor.linear x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)
  letI : (Scheme.QCoh.fourierMukai x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)).Additive := hlin.toAdditive
  letI : Functor.Linear k (Scheme.QCoh.fourierMukai x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)) := hlin.toLinear
  refine { map_add := ?_, map_smul := ?_ }
  · intro F G f g
    apply ObjectProperty.hom_ext
    change ((Scheme.QCoh.fourierMukai x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)).map
        (((coherentToQCoh X).map f) + ((coherentToQCoh X).map g))).hom = _
    exact (Scheme.QCoh.inclusion Y).congr_map
      ((Scheme.QCoh.fourierMukai x y
        (IsCoherentFourierMukaiKernel.toQCoh x y K)).map_add
          (f := (coherentToQCoh X).map f) (g := (coherentToQCoh X).map g))
  · intro F G f r
    apply ObjectProperty.hom_ext
    change ((Scheme.QCoh.fourierMukai x y
      (IsCoherentFourierMukaiKernel.toQCoh x y K)).map
        (r • ((coherentToQCoh X).map f))).hom = _
    exact (Scheme.QCoh.inclusion Y).congr_map
      ((Scheme.QCoh.fourierMukai x y
        (IsCoherentFourierMukaiKernel.toQCoh x y K)).map_smul r
          ((coherentToQCoh X).map f))

/-- The Fourier--Mukai functor restricted to coherent modules is exact. -/
instance instExactLinearOverCoh_restrictFourierMukai (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] :
    ExactLinearOverCoh x y (restrictFourierMukai x y K) := sorry

/-- A morphism of coherent Fourier--Mukai kernels induces a natural transformation
of the associated restricted Fourier--Mukai functors. -/
noncomputable def restrictFourierMukaiMap {K K' : (Limits.pullback x y).Modules}
    [IsCoherentFourierMukaiKernel x y K] [IsCoherentFourierMukaiKernel x y K']
    (α : K ⟶ K') :
    restrictFourierMukai x y K ⟶ restrictFourierMukai x y K' :=
  (SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf).liftNatTrans
    (restrictFourierMukaiUnderlying_obj_isCoherent x y K)
    (restrictFourierMukaiUnderlying_obj_isCoherent x y K')
    (Functor.whiskerLeft (coherentToQCoh X)
      (Functor.whiskerRight
        (Functor.whiskerLeft (Scheme.QCoh.pullback (Limits.pullback.fst x y))
          (Functor.whiskerRight
            (Scheme.QCoh.tensorRightHom
              (homMk (P := Scheme.quasiCoherentModuleProperty (Limits.pullback x y)) α))
            (Scheme.QCoh.pushforward (Limits.pullback.snd x y))))
        (Scheme.QCoh.inclusion Y ⋙ Scheme.Modules.toRingedSpace Y)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The natural transformation induced by the identity of a coherent kernel is
an identity. -/
theorem restrictFourierMukaiMap_id (K : (Limits.pullback x y).Modules)
    [IsCoherentFourierMukaiKernel x y K] :
    restrictFourierMukaiMap x y (𝟙 K) = 𝟙 (restrictFourierMukai x y K) := by
  have h : Scheme.QCoh.tensorRightHom
      (homMk (P := Scheme.quasiCoherentModuleProperty (Limits.pullback x y)) (𝟙 K)) =
      𝟙 (Scheme.QCoh.tensorRight (IsCoherentFourierMukaiKernel.toQCoh x y K)) := by
    simp only [Scheme.QCoh.tensorRightHom, homMk_hom,
      FullSubcategory.restrict.natTrans]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.whiskerLeft_id']
    exact ((Scheme.quasiCoherentModuleProperty (Limits.pullback x y)).fullyFaithfulι.whiskeringRight
      (Scheme.quasiCoherentModuleProperty (Limits.pullback x y)).FullSubcategory).preimage_id
        (X := Scheme.QCoh.tensorRight (IsCoherentFourierMukaiKernel.toQCoh x y K))
  unfold restrictFourierMukaiMap
  erw [h]
  simp only [Functor.whiskerRight_id', Functor.whiskerLeft_id',
    ObjectProperty.liftNatTrans]
  erw [Functor.whiskerLeft_id']
  exact ((SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf).fullyFaithfulι.whiskeringRight
    (RingedSpace.Coh X.toRingedSpace)).preimage_id
      (X := restrictFourierMukai x y K)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The natural transformation induced by a composite of coherent kernel maps
is the composite of the induced natural transformations. -/
theorem restrictFourierMukaiMap_comp {K K' K'' : (Limits.pullback x y).Modules}
    [IsCoherentFourierMukaiKernel x y K] [IsCoherentFourierMukaiKernel x y K']
    [IsCoherentFourierMukaiKernel x y K''] (α : K ⟶ K') (β : K' ⟶ K'') :
    restrictFourierMukaiMap x y (α ≫ β) =
      restrictFourierMukaiMap x y α ≫ restrictFourierMukaiMap x y β := by
  have h : Scheme.QCoh.tensorRightHom
      (homMk (X := IsCoherentFourierMukaiKernel.toQCoh x y K)
        (Y := IsCoherentFourierMukaiKernel.toQCoh x y K'') (α ≫ β)) =
      Scheme.QCoh.tensorRightHom
          (homMk (X := IsCoherentFourierMukaiKernel.toQCoh x y K)
            (Y := IsCoherentFourierMukaiKernel.toQCoh x y K') α) ≫
        Scheme.QCoh.tensorRightHom
          (homMk (X := IsCoherentFourierMukaiKernel.toQCoh x y K')
            (Y := IsCoherentFourierMukaiKernel.toQCoh x y K'') β) := by
    simp only [Scheme.QCoh.tensorRightHom, homMk_hom,
      FullSubcategory.restrict.natTrans, Functor.map_comp,
      Functor.whiskerLeft_comp]
    exact ((Scheme.quasiCoherentModuleProperty (Limits.pullback x y)).fullyFaithfulι.whiskeringRight
      (Scheme.quasiCoherentModuleProperty (Limits.pullback x y)).FullSubcategory).preimage_comp
        (X := Scheme.QCoh.tensorRight (IsCoherentFourierMukaiKernel.toQCoh x y K))
        (Y := Scheme.QCoh.tensorRight (IsCoherentFourierMukaiKernel.toQCoh x y K'))
        (Z := Scheme.QCoh.tensorRight (IsCoherentFourierMukaiKernel.toQCoh x y K'')) _ _
  unfold restrictFourierMukaiMap
  erw [h]
  simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
    ObjectProperty.liftNatTrans]
  exact ((SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf).fullyFaithfulι.whiskeringRight
    (RingedSpace.Coh X.toRingedSpace)).preimage_comp
      (X := restrictFourierMukai x y K) (Y := restrictFourierMukai x y K')
      (Z := restrictFourierMukai x y K'') _ _

/-- The functor sending a coherent Fourier--Mukai kernel to its restricted
Fourier--Mukai functor, viewed as a `k`-linear exact functor. -/
noncomputable def coherentExactFourierMukai :
    coherentFourierMukaiKernel x y ⥤ ExactLinearCohFunctor x y where
  obj K := ⟨restrictFourierMukai x y K.obj, inferInstance⟩
  map {K K'} α := homMk (restrictFourierMukaiMap x y α.hom)
  map_id K := ObjectProperty.hom_ext _ (restrictFourierMukaiMap_id x y K.obj)
  map_comp α β := ObjectProperty.hom_ext _ (restrictFourierMukaiMap_comp x y α.hom β.hom)

/-- The underlying functor of `coherentExactFourierMukai` is
`restrictFourierMukai`. -/
theorem coherentExactFourierMukai_obj (K : coherentFourierMukaiKernel x y) :
    ((coherentExactFourierMukai x y).obj K).obj = restrictFourierMukai x y K.obj :=
  rfl

end

/-- For finite-type schemes over a field with separated source, the coherent
Fourier--Mukai assignment is an equivalence between coherent kernels flat over
the source with support finite over the target and exact linear functors on
coherent modules. -/
instance coherentExactFourierMukai_isEquivalence
    [x.FiniteType] [y.FiniteType] [IsSeparated x] [IsNoetherian X]
    [QuasiCompact (Limits.pullback.snd x y)] [QuasiSeparated (Limits.pullback.snd x y)] :
    (coherentExactFourierMukai x y).IsEquivalence := sorry

end AlgebraicGeometry.Scheme
