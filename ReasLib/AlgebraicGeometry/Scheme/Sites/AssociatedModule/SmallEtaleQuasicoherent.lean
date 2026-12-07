module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose

/-!
# Quasi-coherent modules on the small étale site

This module records closure properties of quasi-coherent module sheaves on the
small étale site of a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty
open AlgebraicGeometry
open Scheme.Etale.Small
open scoped SheafOfModules.RingedSite TensorProduct ChangeOfRings

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent

/-- Left exact additive sheafification on the small étale site, in the original
section universe (which need not contain the objects of the site). -/
theorem hasSheafify (S : Scheme.{u}) :
    HasSheafify (SmallStandardTopology.etale.topology S) AddCommGrpCat.{u} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak _

/-- The same certificate on a slice, constructed from the existing small-site reflector. -/
theorem over_hasSheafify (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S) :
    HasSheafify ((SmallStandardTopology.etale.topology S).over U) AddCommGrpCat.{u} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak _

/-- The certificate needed when restricting a module on a slice once more. -/
theorem overOver_hasSheafify (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (V : Over U) :
    HasSheafify (((SmallStandardTopology.etale.topology S).over U).over V)
      AddCommGrpCat.{u} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak _

/-- Actual restriction of arbitrary modules, without a quasi-coherence assumption. -/
abbrev over (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S) :
    SheafOfModules.{u} (smallStructureSheaf .etale S) ⥤
      SheafOfModules.{u} ((smallStructureSheaf .etale S).over U) :=
  SheafOfModules.overFunctor _ U

/-- Actual restriction on the slice; its source includes arbitrary slice modules. -/
abbrev overOver (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S) (V : Over U) :
    SheafOfModules.{u} ((smallStructureSheaf .etale S).over U) ⥤
      SheafOfModules.{u} (((smallStructureSheaf .etale S).over U).over V) :=
  SheafOfModules.overFunctor _ V

/-- Restriction is additive by its sectionwise formula. Kept local to this interface. -/
local instance over_additive (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S) :
    (over S U).Additive where
  map_add := by intros; rfl

/-- Slice restriction is additive by the same sectionwise formula. -/
local instance overOver_additive (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (V : Over U) : (overOver S U V).Additive where
  map_add := by intros; rfl

/-- Restriction preserves every colimit shape available in the section universe.
This uses continuous/cocontinuous restriction, independently of quasi-coherence. -/
theorem over_preservesColimitsOfShape (S : Scheme.{u})
    (U : SmallStandardTopology.etale.site S) (I : Type v) [Category.{w} I]
    [HasColimitsOfShape I AddCommGrpCat.{u}] :
    PreservesColimitsOfShape I (over S U) := by
  exact SheafOfModules.ContinuousColimits.preservesColimitsOfShape
    (Over.forget U) (𝟙 _)

/-- Iterated restriction has the same colimit property for arbitrary slice modules. -/
theorem overOver_preservesColimitsOfShape (S : Scheme.{u})
    (U : SmallStandardTopology.etale.site S) (V : Over U)
    (I : Type v) [Category.{w} I] [HasColimitsOfShape I AddCommGrpCat.{u}] :
    PreservesColimitsOfShape I (overOver S U V) := by
  exact SheafOfModules.ContinuousColimits.preservesColimitsOfShape
    (Over.forget V) (𝟙 _)

/-- Restriction preserves short exact sequences of arbitrary module sheaves. -/
theorem over_shortExact (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (K : ShortComplex (SheafOfModules.{u} (smallStructureSheaf .etale S)))
    (hK : K.ShortExact) : (K.map (over S U)).ShortExact := by
  letI := hasSheafify S
  letI := over_hasSheafify S U
  letI : PreservesFiniteColimits (over S U) :=
    ⟨fun _ _ _ ↦ over_preservesColimitsOfShape S U _⟩
  letI : PreservesFiniteLimits (over S U) :=
    SheafOfModules.pushforward_preservesFiniteLimits (F := Over.forget U) (𝟙 _)
  exact hK.map_of_exact (over S U)

/-- The corresponding exactness statement on the iterated slice. -/
theorem overOver_shortExact (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (V : Over U)
    (K : ShortComplex (SheafOfModules.{u} ((smallStructureSheaf .etale S).over U)))
    (hK : K.ShortExact) : (K.map (overOver S U V)).ShortExact := by
  letI := over_hasSheafify S U
  letI := overOver_hasSheafify S U V
  letI : PreservesFiniteColimits (overOver S U V) :=
    ⟨fun _ _ _ ↦ overOver_preservesColimitsOfShape S U V _⟩
  letI : PreservesFiniteLimits (overOver S U V) :=
    SheafOfModules.pushforward_preservesFiniteLimits (F := Over.forget V) (𝟙 _)
  exact hK.map_of_exact (overOver S U V)

/-- Sections on the slice are precisely the actual value at its base chart. -/
abbrev overSectionsEquiv (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (M : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    ((over S U).obj M).sections ≃ M.val.obj (Opposite.op U) :=
  SheafOfModules.sectionsOverEquiv M U

/-- Reconstructing a slice section uses the original module restriction map. -/
theorem overSectionsEquiv_symm_apply (S : Scheme.{u})
    {U V : SmallStandardTopology.etale.site S} (f : V ⟶ U)
    (M : SheafOfModules.{u} (smallStructureSheaf .etale S)) (m : M.val.obj (Opposite.op U)) :
    ((overSectionsEquiv S U M).symm m).1 (Opposite.op (Over.mk f)) =
      M.val.map f.op m :=
  SheafOfModules.sectionsOverEquiv_symm_apply M f m

/-- Changing the base of a slice agrees with direct restriction. -/
abbrev overCompIso (S : Scheme.{u}) {U V : SmallStandardTopology.etale.site S}
    (f : V ⟶ U) :
    over S U ⋙ SheafOfModules.overMap (smallStructureSheaf .etale S) f ≅ over S V :=
  SheafOfModules.overFunctorMap _ f

/-- The composition comparison is the identity on actual sections. -/
theorem overCompIso_hom_app (S : Scheme.{u}) {U V : SmallStandardTopology.etale.site S}
    (f : V ⟶ U) (M : SheafOfModules.{u} (smallStructureSheaf .etale S))
    (W : (Over V)ᵒᵖ) (m : M.val.obj (Opposite.op W.unop.left)) :
    ((overCompIso S f).hom.app M).val.app W m = m := rfl

/-- The original, unlifted commutative coefficient sheaf. Its underlying ring
sheaf is the actual `smallStructureSheaf`, rather than the lifted commutative model. -/
def coefficientSheaf (S : Scheme.{u}) :
    Sheaf (SmallStandardTopology.etale.topology S) CommRingCat.{u} :=
  ⟨(SmallStandardTopology.etale.toOver S ⋙ Over.forget S).op ⋙ Scheme.Γ, by
    exact Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget₂ CommRingCat.{u} RingCat.{u}) (smallStructureSheaf .etale S).property⟩

/-- Forgetting commutativity preserves sheaves even when the site is larger
than the coefficient universe. -/
local instance coefficientCompose (S : Scheme.{u}) :
    (SmallStandardTopology.etale.topology S).HasSheafCompose
      (forget₂ CommRingCat.{u} RingCat.{u}) := by
  letI : PreservesLimitsOfSize.{u, u + 1} (forget₂ CommRingCat.{u} RingCat.{u}) :=
    CommRingCat.forget₂Ring_preservesLimitsOfArbitrarySize
  exact CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize _


/-- This is a definitional identification of the actual coefficient sheaf. -/
theorem coefficientSheaf_ringSheaf (S : Scheme.{u}) :
    SheafOfModules.RingedSite.ringSheaf _ (coefficientSheaf S) =
      smallStructureSheaf .etale S := rfl

/-- Tensor in the original section universe, computed by pointwise tensor and sheafification. -/
abbrev tensor (S : Scheme.{u})
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) :=
  SheafOfModules.RingedSite.Tensor.CoefficientChange.sheafTensor (coefficientSheaf S) M N

/-- The tensor used here is canonically the existing monoidal tensor on modules
with these original coefficients. -/
def tensorCanonicalIso (S : Scheme.{u})
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    SheafOfModules.RingedSite.moduleTensor (𝒪 := coefficientSheaf S) M N ≅ tensor S M N :=
  SheafOfModules.RingedSite.Tensor.CoefficientChange.canonicalTensorIso (coefficientSheaf S) M N

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise tensor and restriction agree through identity maps on tensors. -/
def overTensorPresheafIso (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    SheafOfModules.RingedSite.Tensor.CoefficientChange.presheafTensor
      ((coefficientSheaf S).over U) (M.over U).val (N.over U).val ≅
    (SheafOfModules.RingedSite.Tensor.CoefficientChange.presheafTensor
      (coefficientSheaf S) M.val N.val).over U :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n => rfl
    | add a b ha hb => simp only [map_add, ha, hb])

/-- On actual pointwise tensor sections the restriction comparison is the identity. -/
theorem overTensorPresheafIso_hom_app (S : Scheme.{u})
    (U : SmallStandardTopology.etale.site S)
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) (W : (Over U)ᵒᵖ)
    (t : (SheafOfModules.RingedSite.Tensor.CoefficientChange.presheafTensor
      (coefficientSheaf S) M.val N.val).obj (Opposite.op W.unop.left)) :
    (overTensorPresheafIso S U M N).hom.app W t = t := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction commutes with tensor via the pointwise identity and the specified,
proved invertible comparison of sheafification units. -/
def overTensorIso (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    SheafOfModules.RingedSite.Tensor.CoefficientChange.sheafTensor ((coefficientSheaf S).over U)
      (M.over U) (N.over U) ≅ (tensor S M N).over U :=
  (PresheafOfModules.sheafification
    (𝟙 ((smallStructureSheaf .etale S).over U).obj)).mapIso
      (overTensorPresheafIso S U M N) ≪≫
  SheafOfModules.overSheafificationIso (smallStructureSheaf .etale S) U
    (SheafOfModules.RingedSite.Tensor.CoefficientChange.presheafTensor
      (coefficientSheaf S) M.val N.val)

/-- The tensor comparison is explicitly the sheafified pointwise identity
followed by the slice sheafification comparison. -/
theorem overTensorIso_hom (S : Scheme.{u}) (U : SmallStandardTopology.etale.site S)
    (M N : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    (overTensorIso S U M N).hom =
      (PresheafOfModules.sheafification
        (𝟙 ((smallStructureSheaf .etale S).over U).obj)).map
          (overTensorPresheafIso S U M N).hom ≫
      SheafOfModules.overSheafificationComparison (smallStructureSheaf .etale S) U
        (SheafOfModules.RingedSite.Tensor.CoefficientChange.presheafTensor
          (coefficientSheaf S) M.val N.val) := rfl

/-- The actual ring map on sections induced by a map of étale charts. -/
abbrev sectionRingMap (S : Scheme.{u})
    {U V : SmallStandardTopology.etale.site S} (f : V ⟶ U) :=
  ((coefficientSheaf S).obj.map f.op).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical tensor map for an arbitrary module, obtained by extending its
actual restriction map. The source is written `O(V) ⊗[O(U)] F(U)` using
`ModuleCat.extendScalars`; tensor symmetry gives the usual opposite order.
No quasi-coherence or finiteness hypothesis enters this construction. -/
def sectionTensorMap (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S))
    {U V : SmallStandardTopology.etale.site S} (f : V ⟶ U) :
    (ModuleCat.extendScalars (sectionRingMap S f)).obj (F.val.obj (Opposite.op U)) ⟶
      F.val.obj (Opposite.op V) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (sectionRingMap S f) (F.val.map f.op)

/-- On pure tensors the canonical comparison multiplies the actual restricted
section by the coefficient. -/
theorem sectionTensorMap_tmul (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S))
    {U V : SmallStandardTopology.etale.site S} (f : V ⟶ U)
    (a : (coefficientSheaf S).obj.obj (Opposite.op V))
    (m : F.val.obj (Opposite.op U)) :
    sectionTensorMap S F f
      (a ⊗ₜ[(coefficientSheaf S).obj.obj (Opposite.op U), sectionRingMap S f] m) =
        @SMul.smul ((coefficientSheaf S).obj.obj (Opposite.op V))
          (F.val.obj (Opposite.op V)) inferInstance a (F.val.map f.op m) := rfl

/-- The affine tensor condition is a property of an arbitrary module. In
particular this definition does not assume the quasi-coherence it is intended
to characterize. -/
def AffineTensorCondition (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S)) : Prop :=
  ∀ (U V : SmallStandardTopology.etale.site S)
    [IsAffine ((SmallStandardTopology.etale.toOver S).obj U).left]
    [IsAffine ((SmallStandardTopology.etale.toOver S).obj V).left]
    (f : V ⟶ U), IsIso (sectionTensorMap S F f)

/-- The affine base-change criterion for arbitrary modules on the small étale
site (Stacks Project, Tag 0GZX). The maps in `AffineTensorCondition` are the
canonical maps induced by restriction, and both charts are affine. No
finiteness condition on the module or affineness of the base is required. -/
theorem affineTensorCondition_iff_isQuasicoherent (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S)) :
    AffineTensorCondition S F ↔ F.IsQuasicoherent := by
  sorry

/-- Restriction of a quasi-coherent module to any étale chart is quasi-coherent.
The slice and iterated-slice sheafification certificates are used by the
presentation-based restriction theorem. -/
theorem over_isQuasicoherent (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S))
    (U : SmallStandardTopology.etale.site S) [F.IsQuasicoherent] :
    ((over S U).obj F).IsQuasicoherent := by
  letI := hasSheafify S
  letI := over_hasSheafify S U
  letI (V : SmallStandardTopology.etale.site S) := over_hasSheafify S V
  letI (V : SmallStandardTopology.etale.site S) (W : Over V) := overOver_hasSheafify S V W
  letI : HasPullbacks (SmallStandardTopology.etale.site S) :=
    inferInstanceAs (HasPullbacks S.Etale)
  letI : HasBinaryProducts (SmallStandardTopology.etale.site S) :=
    inferInstanceAs (HasBinaryProducts S.Etale)
  exact SheafOfModules.isQuasicoherent_over F U

/-- Quasi-coherence can be detected on a covering family of charts. This
concludes quasi-coherence of the original arbitrary module by gluing local
presentations, rather than merely producing a topological covering. -/
theorem isQuasicoherent_of_coversTop (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S)) {I : Type u}
    (U : I → SmallStandardTopology.etale.site S)
    (hU : (SmallStandardTopology.etale.topology S).CoversTop U)
    (hF : ∀ i, ((over S (U i)).obj F).IsQuasicoherent) :
    F.IsQuasicoherent := by
  letI := hasSheafify S
  letI (V : SmallStandardTopology.etale.site S) := over_hasSheafify S V
  letI (V : SmallStandardTopology.etale.site S) (W : Over V) := overOver_hasSheafify S V W
  letI (i : I) := hF i
  exact SheafOfModules.IsQuasicoherent.of_coversTop F U hU

/-- A covering family detects quasi-coherence in both directions, for every
module and with no finite generation or rank restriction. -/
theorem isQuasicoherent_iff_of_coversTop (S : Scheme.{u})
    (F : SheafOfModules.{u} (smallStructureSheaf .etale S)) {I : Type u}
    (U : I → SmallStandardTopology.etale.site S)
    (hU : (SmallStandardTopology.etale.topology S).CoversTop U) :
    F.IsQuasicoherent ↔ ∀ i, ((over S (U i)).obj F).IsQuasicoherent := by
  constructor
  · intro hF
    letI := hF
    exact fun i ↦ over_isQuasicoherent S F (U i)
  · exact isQuasicoherent_of_coversTop S F U hU

/-- Quasi-coherent modules on the small étale site are closed under colimits
of every universe-compatible shape. -/
@[instance]
theorem closedUnderColimitsOfShape (S : Scheme.{u})
    (J : Type v) [Category.{w} J] :
    IsClosedUnderColimitsOfShape
      (SheafOfModules.isQuasicoherent (smallStructureSheaf .etale S)) J := sorry

/-- A coproduct of quasi-coherent modules on the small étale site is
quasi-coherent. -/
@[instance]
theorem coproduct (S : Scheme.{u}) {ι : Type v}
    (F : ι → SheafOfModules (smallStructureSheaf .etale S))
    [HasCoproduct F] [∀ i, (F i).IsQuasicoherent] :
    (∐ F).IsQuasicoherent := sorry

/-- Quasi-coherent modules on the small étale site form a weak Serre class,
so they are closed under kernels, cokernels, and short-exact two-out-of-three
implications. -/
@[instance]
theorem isWeakSerreClass (S : Scheme.{u}) :
    IsWeakSerreClass
      (SheafOfModules.isQuasicoherent
        (smallCommRingedSite .etale S).structureSheaf) := sorry

/-- The internal Hom from a finitely presented module to a quasi-coherent
module on the small étale site is quasi-coherent. -/
@[instance]
theorem internalHom (S : Scheme.{u})
    (F G : RingedSite.ModuleCat.{u + 1} (smallCommRingedSite .etale S))
    [F.IsFinitePresentation] [G.IsQuasicoherent] :
    ((ihom F).obj G).IsQuasicoherent := sorry

/-- If a commutative local ring has Krull dimension zero, every module on the
small étale ringed site of its spectrum is quasi-coherent. -/
theorem all_isQuasicoherent_of_isLocalRing_of_ringKrullDim_eq_zero
    (R : Type u) [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 0) :
    ∀ F : RingedSite.ModuleCat.{u}
      (ringedSite (Spec (CommRingCat.of R))),
      F.IsQuasicoherent := sorry

end AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent
