module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Invertible modules on a ringed site

This module records the tensor, dual, and evaluation APIs for modules over a
commutative ring sheaf on an arbitrary site.  Its owner is independent of a
specific geometric category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

-- Prefer the canonical categorical operation over the definitionally identical moduleTensor
-- notation brought in by the pure-tensor section API.
scoped infixr:70 (priority := high) " ⊗ " => CategoryTheory.MonoidalCategory.tensorObj

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {𝒪 : Sheaf J CommRingCat.{w}}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace FiniteFreeRetract

variable {R : Sheaf J RingCat.{w}}
omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- A specified retract of a free sheaf has a presentation with relations `1 - r ≫ i`.
This is the explicit finite-presentation step in Stacks 0B8N after constructing the local
split maps; it does not choose a retract or a presentation from an existence predicate. -/
noncomputable def presentationOfRetractFree
    {L : SheafOfModules.{w} R} {I : Type w}
    (s : Retract L (SheafOfModules.free I)) : L.Presentation := by
  let p : L.GeneratingSections :=
    { I := I
      s := L.freeHomEquiv s.r
      epi := by simpa using (inferInstanceAs (Epi s.r)) }
  have hp : p.π = s.r := L.freeHomEquiv.symm_apply_apply s.r
  let d : SheafOfModules.free I ⟶ SheafOfModules.free I := 𝟙 _ - s.r ≫ s.i
  have hd : d ≫ p.π = 0 := by
    rw [hp]
    dsimp only [d]
    simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      s.retract, Category.comp_id, sub_self]
  let q := CategoryTheory.Limits.kernel.lift p.π d hd
  let t : Retract (CategoryTheory.Limits.kernel p.π) (SheafOfModules.free I) :=
    { i := CategoryTheory.Limits.kernel.ι p.π
      r := q
      retract := by
        apply CategoryTheory.Limits.equalizer.hom_ext
        dsimp only [q]
        rw [Category.assoc, CategoryTheory.Limits.kernel.lift_ι, Category.id_comp]
        dsimp only [d]
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← hp,
          CategoryTheory.Limits.kernel.condition, CategoryTheory.Limits.zero_comp, sub_zero] }
  exact
    { generators := p
      relations :=
        { I := I
          s := (CategoryTheory.Limits.kernel p.π).freeHomEquiv q
          epi := by
            letI : IsSplitEpi q := ⟨⟨t.splitEpi⟩⟩
            simpa using (inferInstanceAs (Epi q)) } }

/-- The generator map in the retract presentation is the supplied split epimorphism. -/
@[simp]
theorem presentationOfRetractFree_π
    {L : SheafOfModules.{w} R} {I : Type w}
    (s : Retract L (SheafOfModules.free I)) :
    (presentationOfRetractFree s).generators.π = s.r :=
  L.freeHomEquiv.symm_apply_apply s.r

/-- The explicit retract presentation has finite generator and relation families when the
specified free sheaf has a finite basis. -/
theorem presentationOfRetractFree_isFinite
    {L : SheafOfModules.{w} R} {I : Type w} [Finite I]
    (s : Retract L (SheafOfModules.free I)) :
    (presentationOfRetractFree s).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite I)⟩

section Cover

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Specified free retracts on a specified cover give quasicoherent data, by applying the
explicit retract presentation on each slice. No cover or retraction is selected here. -/
noncomputable def quasicoherentDataOfRetractCover
    {L : SheafOfModules.{w} R} {ι : Type u}
    (X : ι → C) (hX : J.CoversTop X) (I : ι → Type w)
    (s : ∀ j, Retract (L.over (X j)) (SheafOfModules.free (I j))) :
    L.QuasicoherentData where
  I := ι
  X := X
  coversTop := hX
  presentation j := presentationOfRetractFree (R := R.over (X j)) (s j)

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A specified covering by retracts of finite free sheaves gives a finite presentation.
The remaining invertible-sheaf argument must construct these covering and splitting data. -/
theorem isFinitePresentation_of_retractCover
    {L : SheafOfModules.{w} R} {ι : Type u}
    (X : ι → C) (hX : J.CoversTop X) (I : ι → Type w) [∀ j, Finite (I j)]
    (s : ∀ j, Retract (L.over (X j)) (SheafOfModules.free (I j))) :
    L.IsFinitePresentation :=
  ⟨⟨quasicoherentDataOfRetractCover X hX I s,
    { isFinite_presentation := fun j ↦
        presentationOfRetractFree_isFinite (R := R.over (X j)) (s j) }⟩⟩

end Cover

end FiniteFreeRetract

section Duality

/-- The internal-Hom dual of a module with values in the structure module. -/
@[stacks 040A "(2), dual object", stacks 01CT "(2), dual object"]
abbrev dual
    (L : ringedSiteModuleCategory J 𝒪) [Closed L] : ringedSiteModuleCategory J 𝒪 :=
  (ihom L).obj (SheafOfModules.unit (ringSheaf J 𝒪))

namespace dual

/-- The structure-module-valued internal-Hom dual of an invertible module is invertible. The
`Closed L` input keeps the instance head definitionally aligned with the caller's chosen
internal-Hom structure. -/
@[stacks 040A "(2), dual", stacks 01CT "(2), dual"]
instance isInvertible
    (L : ringedSiteModuleCategory J 𝒪) [Closed L]
    [MonoidalCategory.isInvertibleObject L] :
    MonoidalCategory.isInvertibleObject (dual L) :=
  MonoidalCategory.isInvertibleObject.of_iso
    ((ihom L).mapIso (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).symm)
    (inferInstance : MonoidalCategory.isInvertibleObject
      ((ihom L).obj (𝟙_ (ringedSiteModuleCategory J 𝒪))))

/-- Evaluation into the structure module is an isomorphism for an invertible module. The
`Closed L` input preserves the caller's chosen evaluation morphism. -/
@[stacks 040A "(2), evaluation", stacks 01CT "(2), evaluation"]
instance evaluationIsIso
    (L : ringedSiteModuleCategory J 𝒪) [Closed L]
    [MonoidalCategory.isInvertibleObject L] :
    IsIso ((ihom.ev L).app (SheafOfModules.unit (ringSheaf J 𝒪))) := by
  let S := SheafOfModules.unit (ringSheaf J 𝒪)
  let u : S ≅ 𝟙_ (ringedSiteModuleCategory J 𝒪) :=
    unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  -- Local instance justification (proof-local temporary data): the unit normalization is needed to transport evaluation from the tensor unit to the structure module.
  haveI : IsIso u.hom := u.isIso_hom
  have hwhisk : IsIso (L ◁ (ihom L).map u.hom) := by infer_instance
  have heval : IsIso ((ihom.ev L).app (𝟙_ (ringedSiteModuleCategory J 𝒪))) :=
    MonoidalCategory.isInvertibleObject.evaluationIsIso L
  -- Local instance justification (proof-local temporary data): this composite is the transported evaluation map used to recover the evaluation at the structure module.
  haveI : IsIso ((ihom.ev L).app S ≫ u.hom) := by
    rw [← ihom.ev_naturality (A := L) u.hom]
    exact IsIso.comp_isIso' hwhisk heval
  exact IsIso.of_isIso_comp_right ((ihom.ev L).app S) u.hom

/-- Right-tensor equivalence of a module implies right-tensor equivalence of its dual. The
equivalence proof is explicit because this is a bridge from the legacy criterion to the canonical
invertible-object API. -/
@[stacks 040A "(2), right-tensor bridge", stacks 01CT "(2), right-tensor bridge"]
theorem tensorRightIsEquivalence
    (L : ringedSiteModuleCategory J 𝒪) [Closed L]
    (hL : Functor.IsEquivalence (tensorRight L)) :
    Functor.IsEquivalence (tensorRight (dual L)) := by
  -- Local instance justification (proof-local temporary data): `hL` supplies the invertibility witness for the caller's chosen module.
  letI : MonoidalCategory.isInvertibleObject L :=
    MonoidalCategory.isInvertibleObject.ofTensorRight L hL
  -- Local instance justification (proof-local temporary data): the dual invertibility witness is derived from the explicit witness for `L`.
  letI : MonoidalCategory.isInvertibleObject (dual L) := dual.isInvertible L
  infer_instance

/-- A specified tensor inverse of `L` is canonically isomorphic to its
structure-module-valued internal-Hom dual. -/
@[stacks 0B8N "consequence (3)"]
noncomputable def isoOfTensorInverse
    (L N : ringedSiteModuleCategory J 𝒪) [Closed L]
    (e : L ⊗ N ≅ unitModule J 𝒪) : N ≅ dual L :=
  MonoidalClosed.RightInverse.isoIhomUnit L N
      (e ≪≫ unitIsoTensorUnit (J := J) (𝒪 := 𝒪)) ≪≫
    (ihom L).mapIso (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).symm

/-- The forward map of `isoOfTensorInverse` is the generic tensor-inverse comparison followed
by the internal-Hom image of the tensor-unit normalization. -/
theorem isoOfTensorInverse_hom
    (L N : ringedSiteModuleCategory J 𝒪) [Closed L]
    (e : L ⊗ N ≅ unitModule J 𝒪) :
    (isoOfTensorInverse L N e).hom =
      (MonoidalClosed.RightInverse.isoIhomUnit L N
        (e ≪≫ unitIsoTensorUnit (J := J) (𝒪 := 𝒪))).hom ≫
      ((ihom L).mapIso (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).symm).hom :=
  rfl

/-- Uncurrying the forward tensor-inverse comparison recovers the normalized evaluation into
the structure module. -/
theorem uncurry_isoOfTensorInverse_hom
    (L N : ringedSiteModuleCategory J 𝒪) [Closed L]
    (e : L ⊗ N ≅ unitModule J 𝒪) :
    uncurry (isoOfTensorInverse L N e).hom =
      (ExactPairing.braidedSwap
        (MonoidalClosed.RightInverse.pairing L N
          (e ≪≫ unitIsoTensorUnit (J := J) (𝒪 := 𝒪)))).evaluation' ≫
        (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv := by
  rw [isoOfTensorInverse_hom, Functor.mapIso_hom,
    MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.RightInverse.uncurry_isoIhomUnit_hom]
  rfl

end dual

end Duality

namespace FiniteFreeRetract

open Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

/-- The automorphism in the finite-presentation argument of Stacks 0B8N. Both directions
are composites of the specified tensor inverse, symmetry, associativity, and unit maps. -/
noncomputable def tensorInverseAutomorphism
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪) : L ≅ L :=
  let t := e ≪≫ unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  (ρ_ L).symm ≪≫ (Iso.refl L ⊗ᵢ t.symm) ≪≫
    (α_ L L N).symm ≪≫ ((β_ L L) ⊗ᵢ Iso.refl N) ≪≫
    α_ L L N ≪≫ (Iso.refl L ⊗ᵢ t) ≪≫ ρ_ L

/-- Pairing against an actual section on a slice, evaluated objectwise. -/
noncomputable def tensorInverseCoefficient
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪)
    (U : C) (y : N.val.obj (op U)) :
    L.over U ⟶ SheafOfModules.unit ((ringSheaf J 𝒪).over U) where
  val :=
    { app := fun V ↦ ModuleCat.ofHom
        ((e.hom.val.app (op V.unop.left)).hom.comp
          ((tensorSectionLinear 𝒪 L N (op V.unop.left)).flip
            (N.val.map V.unop.hom.op y)))
      naturality := by
        intro V W f
        ext x
        change e.hom.val.app (op W.unop.left)
            (tensorSection 𝒪 (op W.unop.left)
              (L.val.map f.unop.left.op x) (N.val.map W.unop.hom.op y)) =
          (unitModule J 𝒪).val.map f.unop.left.op
            (e.hom.val.app (op V.unop.left)
              (tensorSection 𝒪 (op V.unop.left) x (N.val.map V.unop.hom.op y)))
        rw [← PresheafOfModules.naturality_apply, tensorSection_map]
        congr 2
        rw [← N.val.map_comp_apply, ← op_comp, Over.w] }

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The coordinate map to a finite free sheaf uses the specified sections of the inverse. -/
noncomputable def tensorInverseInjection
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪)
    (U : C) (n : ℕ) (y : Fin n → N.val.obj (op U)) :
    L.over U ⟶ (SheafOfModules.free (ULift.{w} (Fin n)) :
      SheafOfModules ((ringSheaf J 𝒪).over U)) :=
  ∑ j : Fin n, tensorInverseCoefficient L N e U (y j) ≫ SheafOfModules.ιFree (ULift.up j)

/-- The projection from a finite free sheaf is specified by the actual sections of `L`. -/
noncomputable def tensorInverseProjection
    (L : ringedSiteModuleCategory J 𝒪) (U : C) (n : ℕ)
    (x : Fin n → L.val.obj (op U)) :
    (SheafOfModules.free (ULift.{w} (Fin n)) :
      SheafOfModules ((ringSheaf J 𝒪).over U)) ⟶ L.over U :=
  (L.over U).freeHomEquiv.symm
    (fun j ↦ (SheafOfModules.sectionsOverEquiv L U).symm (x j.down))

/-- Finite pure-tensor expressions for the inverse image of `1`. The equality records the
actual tensor section, rather than assuming local freeness or a splitting. -/
structure TensorInverseExpression
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪) where
  U : C
  n : ℕ
  x : Fin n → L.val.obj (op U)
  y : Fin n → N.val.obj (op U)
  unit_eq : (∑ j, tensorSection 𝒪 (op U) (x j) (y j)) = e.inv.val.app (op U) (1 : 𝒪.obj.obj (op U))

omit [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The finite expressions above cover the site. Local surjectivity of the actual
sheafification unit supplies pointwise tensors, and tensor induction supplies finite sums. -/
theorem tensorInverseExpressions_cover
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪) :
    J.CoversTop (fun d : TensorInverseExpression L N e ↦ d.U) := by
  intro U
  let P := PresheafOfModules.Monoidal.tensorObj L.val N.val
  let f := moduleSheafificationUnitToVal 𝒪 P ≫
    (ModuleSheafification.tensorObjIso 𝒪 L N).inv.val
  let m := e.inv.val.app (op U) (1 : 𝒪.obj.obj (op U))
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj).map f) := by
    letI : Presheaf.IsLocallySurjective J
        ((PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj).map
          ((moduleSheafificationUnit 𝒪).app P)) := by
      change Presheaf.IsLocallySurjective J (toSheafify J P.presheaf)
      infer_instance
    letI : IsIso (ModuleSheafification.tensorObjIso 𝒪 L N).inv.val :=
      ((SheafOfModules.forget (ringSheaf J 𝒪)).mapIso
        (ModuleSheafification.tensorObjIso 𝒪 L N)).isIso_inv
    dsimp only [f, moduleSheafificationUnitToVal]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  apply J.superset_covering _
    (Presheaf.imageSieve_mem J
      ((PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj).map f) m)
  intro V a ha
  obtain ⟨t, ht⟩ := ha
  obtain ⟨n, x, y, hsum⟩ := TensorProduct.exists_sum_tmul_eq t
  have hm : ((CategoryTheory.MonoidalCategory.tensorObj L N)).val.map a.op m = e.inv.val.app (op V) (1 : 𝒪.obj.obj (op V)) := by
    dsimp only [m]
    rw [← PresheafOfModules.naturality_apply]
    change e.inv.val.app (op V) (𝒪.obj.map a.op 1) = _
    rw [map_one]
  have hrepr : (∑ j, tensorSection 𝒪 (op V) (x j) (y j)) =
      e.inv.val.app (op V) (1 : 𝒪.obj.obj (op V)) := by
    change f.app (op V) t = ((CategoryTheory.MonoidalCategory.tensorObj L N)).val.map a.op m at ht
    rw [hsum] at ht
    rw [map_sum] at ht
    exact ht.trans hm
  exact ⟨⟨V, n, x, y, hrepr⟩, ⟨𝟙 V⟩⟩

omit [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] in
set_option maxRecDepth 2048 in
/-- The structural automorphism is the finite sum of the coordinate operators. -/
theorem tensorInverseAutomorphism_apply
    (L N : ringedSiteModuleCategory J 𝒪)
    (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪)
    (U : Cᵒᵖ) (n : ℕ) (x : Fin n → L.val.obj U) (y : Fin n → N.val.obj U)
    (h : (∑ j, tensorSection 𝒪 U (x j) (y j)) =
      e.inv.val.app U (1 : 𝒪.obj.obj U)) (z : L.val.obj U) :
    (tensorInverseAutomorphism L N e).hom.val.app U z =
      ∑ j, e.hom.val.app U (tensorSection 𝒪 U z (y j)) • x j := by
  let t := e ≪≫ unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  let k : L ⊗ (L ⊗ N) ⟶ L :=
    (α_ L L N).inv ≫ tensorHom (β_ L L).hom (𝟙 N) ≫
      (α_ L L N).hom ≫ tensorHom (𝟙 L) t.hom ≫ (ρ_ L).hom
  have hunit : t.inv.val.app U
      ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U (1 : 𝒪.obj.obj U)) =
        e.inv.val.app U (1 : 𝒪.obj.obj U) := by
    change e.inv.val.app U
      (((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom ≫
        (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv).val.app U _) = _
    rw [Iso.hom_inv_id]
    rfl
  change k.val.app U ((tensorHom (𝟙 L) t.inv).val.app U ((ρ_ L).inv.val.app U z)) = _
  rw [tensorSection_rightUnitor_inv, tensorSection_naturality]
  change k.val.app U (tensorSection 𝒪 U z (t.inv.val.app U _)) = _
  rw [hunit, ← h]
  change k.val.app U ((tensorSectionLinear 𝒪 L (L ⊗ N) U z)
    (∑ j, tensorSection 𝒪 U (x j) (y j))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have ha : (α_ L L N).inv.val.app U
      (tensorSection 𝒪 U z (tensorSection 𝒪 U (x j) (y j))) =
        tensorSection 𝒪 U (tensorSection 𝒪 U z (x j)) (y j) := by
    rw [← tensorSection_assoc]
    exact congrArg (fun f ↦ f.val.app U
      (tensorSection 𝒪 U (tensorSection 𝒪 U z (x j)) (y j))) (α_ L L N).hom_inv_id
  change (ρ_ L).hom.val.app U
    ((tensorHom (𝟙 L) t.hom).val.app U
      ((α_ L L N).hom.val.app U
        ((tensorHom (β_ L L).hom (𝟙 N)).val.app U
          ((α_ L L N).inv.val.app U
            (tensorSection 𝒪 U z (tensorSection 𝒪 U (x j) (y j))))))) = _
  rw [ha, tensorSection_naturality, tensorSection_braiding]
  change (ρ_ L).hom.val.app U
    ((tensorHom (𝟙 L) t.hom).val.app U
      ((α_ L L N).hom.val.app U
        (tensorSection 𝒪 U (tensorSection 𝒪 U (x j) z) (y j)))) = _
  rw [tensorSection_assoc, tensorSection_naturality]
  change (ρ_ L).hom.val.app U
    (tensorSection 𝒪 U (x j)
      ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U
        (e.hom.val.app U (tensorSection 𝒪 U z (y j))))) = _
  exact tensorSection_rightUnitor 𝒪 U (x j) _

set_option maxRecDepth 2048 in
/-- Computing the structural automorphism on a finite expression gives the two coordinate
maps. This is the pure-tensor associativity and unit computation in Stacks 0B8N. -/
theorem tensorInverse_factorization
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪)
    (d : TensorInverseExpression L N e) :
    tensorInverseInjection L N e d.U d.n d.y ≫
        tensorInverseProjection L d.U d.n d.x =
      (tensorInverseAutomorphism L N e).hom.over d.U := by
  have hproj (j : Fin d.n) :
      SheafOfModules.ιFree (ULift.up j) ≫ tensorInverseProjection L d.U d.n d.x =
        (L.over d.U).unitHomEquiv.symm
          ((SheafOfModules.sectionsOverEquiv L d.U).symm (d.x j)) := by
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
      tensorInverseProjection, Equiv.apply_symm_apply]
  unfold tensorInverseInjection
  rw [Preadditive.sum_comp]
  simp_rw [Category.assoc, hproj]
  ext V z
  have hunit : (∑ j, tensorSection 𝒪 (op V.unop.left)
      (L.val.map V.unop.hom.op (d.x j)) (N.val.map V.unop.hom.op (d.y j))) =
      e.inv.val.app (op V.unop.left) (1 : 𝒪.obj.obj (op V.unop.left)) := by
    have h := congrArg (fun s ↦ (L ⊗ N).val.map V.unop.hom.op s) d.unit_eq
    rw [map_sum] at h
    simp_rw [tensorSection_map] at h
    rw [← PresheafOfModules.naturality_apply] at h
    simpa only [show (unitModule J 𝒪).val.map V.unop.hom.op
      (1 : 𝒪.obj.obj (op d.U)) = (1 : 𝒪.obj.obj (op V.unop.left)) from
        (𝒪.obj.map V.unop.hom.op).hom.map_one] using h
  change ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ V).map
    (∑ j, tensorInverseCoefficient L N e d.U (d.y j) ≫
      (L.over d.U).unitHomEquiv.symm
        ((SheafOfModules.sectionsOverEquiv L d.U).symm (d.x j)))).hom z =
    (tensorInverseAutomorphism L N e).hom.val.app (op V.unop.left) z
  rw [tensorInverseAutomorphism_apply L N e (op V.unop.left) d.n _ _ hunit]
  rw [Functor.map_sum]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change (e.hom.val.app (op V.unop.left)
    (tensorSection 𝒪 (op V.unop.left) z (N.val.map V.unop.hom.op (d.y j))) :
      𝒪.obj.obj (op V.unop.left)) •
    (show L.val.obj (op V.unop.left) from
      ((SheafOfModules.sectionsOverEquiv L d.U).symm (d.x j)).val V) = _
  congr 1
  change ((SheafOfModules.overSectionsEquivEvaluation (L.over d.U)).symm
    (d.x j)).val (op V.unop) = _
  rw [SheafOfModules.overSectionsEquivEvaluation_symm_apply]
  change L.val.map ((Over.mkIdTerminal.from V.unop).left).op (d.x j) = _
  rw [Over.mkIdTerminal_from_left]
  rfl


/-- The retract is explicit: correct the coordinate projection by the inverse of the
structural automorphism, whose inverse data were already specified above. -/
noncomputable def tensorInverseRetract
    (L N : ringedSiteModuleCategory J 𝒪) (e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪)
    (d : TensorInverseExpression L N e) :
    Retract (L.over d.U) (SheafOfModules.free (ULift.{w} (Fin d.n))) where
  i := tensorInverseInjection L N e d.U d.n d.y
  r := tensorInverseProjection L d.U d.n d.x ≫
    (tensorInverseAutomorphism L N e).inv.over d.U
  retract := by
    rw [← Category.assoc, tensorInverse_factorization]
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
    exact (SheafOfModules.overFunctor (ringSheaf J 𝒪) d.U).map_id L

end FiniteFreeRetract

section Consequences

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C,
  (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option maxRecDepth 2048 in
/-- An invertible module sheaf is finitely presented. This is the canonical Mathlib
finite-presentation predicate on the module sheaf itself, not an ambient `Fact` rebuilding the
property on every slice. -/
@[stacks 0B8N "consequence (1), finite presentation"]
instance isFinitePresentation_of_isInvertible
    (L : ringedSiteModuleCategory J 𝒪) [MonoidalCategory.isInvertibleObject L] :
    L.IsFinitePresentation := by
  let N := MonoidalCategory.isInvertibleObject.inverse L
  let e : (CategoryTheory.MonoidalCategory.tensorObj L N) ≅ unitModule J 𝒪 :=
    MonoidalCategory.isInvertibleObject.tensorInverseIso L ≪≫
      (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).symm
  let q : L.QuasicoherentData :=
    { I := FiniteFreeRetract.TensorInverseExpression L N e
      X := fun d ↦ d.U
      coversTop := FiniteFreeRetract.tensorInverseExpressions_cover L N e
      presentation d := FiniteFreeRetract.presentationOfRetractFree
        (FiniteFreeRetract.tensorInverseRetract L N e d) }
  exact ⟨⟨q.shrink,
    { isFinite_presentation := fun i ↦ by
        change (q.presentation i.2.choose).IsFinite
        exact FiniteFreeRetract.presentationOfRetractFree_isFinite
          (FiniteFreeRetract.tensorInverseRetract L N e i.2.choose) }⟩⟩

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- An invertible module sheaf is locally a retract of a finite free module sheaf. -/
@[stacks 0B8N "consequence (2)"]
instance FiniteFreeRetract.isLocal_of_isInvertible
    (L : ringedSiteModuleCategory J 𝒪) [MonoidalCategory.isInvertibleObject L] :
    FiniteFreeRetract.IsLocal L := sorry

end Consequences

end SheafOfModules.RingedSite
