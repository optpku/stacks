module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Structure

/-!
# Module sheaves along closed immersions

Pushforward along a closed immersion is exact, its adjunction counit is
invertible, and the adjunction unit identifies a module modulo the defining
ideal action with its pullback followed by pushforward.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S}

/-- Pushforward of module sheaves along a closed immersion of algebraic spaces is exact. -/
theorem Modules.pushforward_exact (i : Z ⟶ X) [IsClosedImmersion i] :
    exactFunctor Z.Modules X.Modules (Modules.pushforward i) :=
  sorry

/-- For a closed immersion of algebraic spaces, the adjunction unit induces an
isomorphism from every module modulo the defining ideal action to its pullback
followed by pushforward. -/
@[instance]
theorem IsClosedImmersion.isIso_quotientByIdealComparison (i : Z ⟶ X)
    [IsClosedImmersion i] (F : X.Modules) :
    IsIso (Modules.quotientByIdealComparison i F) :=
  sorry

/-- The pullback-pushforward adjunction counit for a closed immersion of algebraic
spaces is an isomorphism on every module sheaf. -/
@[instance]
theorem IsClosedImmersion.isIso_modulesAdjunction_counit (i : Z ⟶ X)
    [IsClosedImmersion i] :
    IsIso (Modules.pullbackPushforwardAdjunction i).counit :=
  sorry

namespace Modules

set_option backward.isDefEq.respectTransparency false in
/-- The actual cokernel projection kills ideal multiples of sections. -/
theorem quotientByIdeal_π_smul_eq_zero {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (a : (structureSheaf X).obj.obj U)
    (ha : a ∈ SheafOfModules.RingedSite.IdealSheaf.sections (toCommSubobject I) U)
    (m : F.val.obj U) :
    (quotientByIdeal.π I F).val.app U (a • m) = 0 := by
  let O := commStructureSheaf X
  let K := toCommSubobject I
  let M := toComm F
  let P := PresheafOfModules.Monoidal.tensorObj
    (SheafOfModules.RingedSite.unitModule (smallEtaleTopology X) O).val M.val
  have hP : Presheaf.IsSheaf (smallEtaleTopology X) P.presheaf := by
    exact (Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf
        (SheafOfModules.RingedSite.ringSheaf (smallEtaleTopology X) O).obj).mapIso
          (λ_ M.val))).mpr M.isSheaf
  have hη : Function.Surjective
      ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal O P).app U).hom := by
    letI := isIso_toSheafify (smallEtaleTopology X) hP
    exact (ConcreteCategory.bijective_of_isIso
      ((toSheafify (smallEtaleTopology X) P.presheaf).app U)).surjective
  let e := SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso O
    (SheafOfModules.RingedSite.unitModule (smallEtaleTopology X) O) M
  have he : Function.Surjective (e.inv.val.app U).hom := by
    intro x
    refine ⟨e.hom.val.app U x, ?_⟩
    exact congrArg (fun k ↦ k.val.app U x) e.hom_inv_id
  have hl : Function.Surjective ((λ_ M.val).inv.app U).hom := by
    intro x
    refine ⟨(λ_ M.val).hom.app U x, ?_⟩
    exact congrArg (fun k ↦ k.app U x) (λ_ M.val).hom_inv_id
  have ht : Function.Surjective
      (SheafOfModules.RingedSite.tensorSection O
        (F := SheafOfModules.RingedSite.unitModule (smallEtaleTopology X) O)
        (G := M) U (1 : O.obj.obj U)) := by
    intro x
    obtain ⟨z, hz⟩ := he x
    obtain ⟨t, ht⟩ := hη z
    obtain ⟨y, hy⟩ := hl t
    refine ⟨y, ?_⟩
    change e.inv.val.app U
      ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal O P).app U
        ((1 : O.obj.obj U) ⊗ₜ[O.obj.obj U] y)) = x
    change (1 : O.obj.obj U) ⊗ₜ[O.obj.obj U] y = t at hy
    rw [hy, ht, hz]
  let eAct := (SheafOfModules.RingedSite.unitIsoTensorUnit
    (J := smallEtaleTopology X) (𝒪 := O) ▷ᵢ M) ≪≫ λ_ M
  have hAct : Function.Surjective (eAct.hom.val.app U).hom := by
    intro x
    refine ⟨eAct.inv.val.app U x, ?_⟩
    exact congrArg (fun k ↦ k.val.app U x) eAct.inv_hom_id
  obtain ⟨y, hy⟩ := hAct.comp ht m
  obtain ⟨s, hs⟩ := (SheafOfModules.RingedSite.IdealSheaf.mem_sections K U a).mp ha
  have hz : (quotientByIdeal.π I F).val.app U
      ((SheafOfModules.RingedSite.IdealSheaf.action K M).val.app U
        (SheafOfModules.RingedSite.tensorSection O U s y)) = 0 :=
    congrArg (fun k ↦ k.val.app U (SheafOfModules.RingedSite.tensorSection O U s y))
      (cokernel.condition (idealAction I F))
  have hinc : ((K.arrow ▷ M).val.app U)
      (SheafOfModules.RingedSite.tensorSection O U s y) =
    SheafOfModules.RingedSite.tensorSection O U
      (SheafOfModules.Subobject.inclusionApp K U s) y := by
    simpa using SheafOfModules.RingedSite.tensorSection_naturality O K.arrow (𝟙 M) U s y
  change (quotientByIdeal.π I F).val.app U
    ((eAct.hom.val.app U) (((K.arrow ▷ M).val.app U)
      (SheafOfModules.RingedSite.tensorSection O U s y))) = 0 at hz
  rw [hinc, hs] at hz
  have hscalar : SheafOfModules.RingedSite.tensorSection O
      (F := SheafOfModules.RingedSite.unitModule (smallEtaleTopology X) O) (G := M) U a y =
      a • SheafOfModules.RingedSite.tensorSection O U (1 : O.obj.obj U) y := by
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply,
      SheafOfModules.RingedSite.tensorSectionLinear_apply] using
      LinearMap.congr_fun
        ((SheafOfModules.RingedSite.tensorSectionLinear O
          (SheafOfModules.RingedSite.unitModule (smallEtaleTopology X) O) M U).map_smul
            a (1 : O.obj.obj U)) y
  change (eAct.hom.val.app U)
    (SheafOfModules.RingedSite.tensorSection O U (1 : O.obj.obj U) y) = m at hy
  rw [hscalar, map_smul] at hz
  have hm := congrArg
    (fun z : F.val.obj U ↦ (quotientByIdeal.π I F).val.app U (a • z)) hy
  exact hm.symm.trans hz

/-- The ideal acts trivially on the quotient by its action. -/
theorem idealAction_quotientByIdeal_eq_zero {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) :
    idealAction I (quotientByIdeal I F) = 0 := by
  sorry

/-- For an annihilated module, the reverse quotient map is descent of the identity.
This is the cokernel form of the action map `[r] ⊗ m ↦ r • m`. -/
def quotientByIdealDescOfAnnihilated {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (h : idealAction I F = 0) :
    quotientByIdeal I F ⟶ F :=
  cokernel.desc (idealAction I F) (𝟙 F) (by simp [h])

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem π_comp_quotientByIdealDescOfAnnihilated {S : Scheme.{u}}
    {X : AlgebraicSpace S} (I : IdealSubobject X) (F : X.Modules)
    (h : idealAction I F = 0) :
    quotientByIdeal.π I F ≫ quotientByIdealDescOfAnnihilated I F h = 𝟙 F := by
  exact cokernel.π_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem quotientByIdealDescOfAnnihilated_comp_π {S : Scheme.{u}}
    {X : AlgebraicSpace S} (I : IdealSubobject X) (F : X.Modules)
    (h : idealAction I F = 0) :
    quotientByIdealDescOfAnnihilated I F h ≫ quotientByIdeal.π I F = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (idealAction I F))).mp
  change quotientByIdeal.π I F ≫
      (quotientByIdealDescOfAnnihilated I F h ≫ quotientByIdeal.π I F) =
    quotientByIdeal.π I F ≫ 𝟙 _
  rw [← Category.assoc, π_comp_quotientByIdealDescOfAnnihilated,
    Category.id_comp, Category.comp_id]

/-- Transport from geometric pullback-pushforward to the sheafified quotient tensor.
Only the inverse of the already specified closed-immersion comparison is used.
The second map is descent of the actual tensor unit, independently of annihilation. -/
def supportedTensorComparison {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules) :
    (pushforward i).obj ((pullback i).obj F) ⟶
      ofComm (SheafOfModules.RingedSite.AnnihilatedTensor.tensorSheaf
        (O := commStructureSheaf X) (toCommSubobject (Hom.idealSheafSubobject i))
        (toComm F)) :=
  inv (quotientByIdealComparison i F) ≫
    quotientByIdealToTensor (Hom.idealSheafSubobject i) F

set_option backward.isDefEq.respectTransparency false in
/-- The geometric unit becomes the actual quotient-tensor unit under the comparison. -/
theorem unit_comp_supportedTensorComparison {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules) :
    (pullbackPushforwardAdjunction i).unit.app F ≫ supportedTensorComparison i F =
      ofCommMap (SheafOfModules.RingedSite.AnnihilatedTensor.unit
        (O := commStructureSheaf X) (toCommSubobject (Hom.idealSheafSubobject i))
        (toComm F)) := by
  rw [← π_comp_comparison]
  unfold supportedTensorComparison
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact π_comp_quotientByIdealToTensor
    (Hom.idealSheafSubobject i) F

/-- On sections the geometric comparison sends the actual unit to `1 ⊗ m`. -/
theorem supportedTensorComparison_apply_unit {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (V : (smallEtaleSite X)ᵒᵖ) (m : F.val.obj V) :
    (supportedTensorComparison i F).val.app V
        (((pullbackPushforwardAdjunction i).unit.app F).val.app V m) =
      SheafOfModules.RingedSite.AnnihilatedTensor.sheafGenerator
        (O := commStructureSheaf X) (toCommSubobject (Hom.idealSheafSubobject i))
        (toComm F) V 1 m :=
  congrArg (fun f ↦ f.val.app V m) (unit_comp_supportedTensorComparison i F)

/-- The supported-unit inverse applies the sheafified action `[a] ⊗ m ↦ a • m`
after the canonical geometric-to-tensor comparison.  The comparison uses the
existing D1 inverse of `quotientByIdealComparison`; no new inverse is selected. -/
def supportedUnitInv {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (h : idealAction (Hom.idealSheafSubobject i) F = 0) :
    (pushforward i).obj ((pullback i).obj F) ⟶ F :=
  supportedTensorComparison i F ≫
    annihilatedTensorSheafAction (Hom.idealSheafSubobject i) F h

/-- A geometric section represented by `[a] ⊗ m` is reconstructed as `a • m`. -/
theorem supportedUnitInv_apply_tensorGenerator {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (h : idealAction (Hom.idealSheafSubobject i) F = 0)
    (V : (smallEtaleSite X)ᵒᵖ) (a : (commStructureSheaf X).obj.obj V)
    (m : F.val.obj V) (y : ((pushforward i).obj ((pullback i).obj F)).val.obj V)
    (hy : (supportedTensorComparison i F).val.app V y =
      SheafOfModules.RingedSite.AnnihilatedTensor.sheafGenerator
        (O := commStructureSheaf X) (toCommSubobject (Hom.idealSheafSubobject i))
        (toComm F) V a m) :
    (supportedUnitInv i F h).val.app V y = a • m := by
  change (annihilatedTensorSheafAction (Hom.idealSheafSubobject i) F h).val.app V
    ((supportedTensorComparison i F).val.app V y) = a • m
  rw [hy, annihilatedTensorSheafAction_generator]

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the former fixed quotient-comparison inverse. -/
theorem supportedUnitInv_eq_fixedInverse {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (h : idealAction (Hom.idealSheafSubobject i) F = 0) :
    supportedUnitInv i F h = inv (quotientByIdealComparison i F) ≫
      quotientByIdealDescOfAnnihilated (Hom.idealSheafSubobject i) F h := by
  unfold supportedUnitInv supportedTensorComparison
  rw [Category.assoc]
  congr 1
  apply (cancel_epi (cokernel.π
    (idealAction (Hom.idealSheafSubobject i) F))).mp
  change quotientByIdeal.π (Hom.idealSheafSubobject i) F ≫
      (quotientByIdealToTensor (Hom.idealSheafSubobject i) F ≫
        annihilatedTensorSheafAction (Hom.idealSheafSubobject i) F h) =
    quotientByIdeal.π (Hom.idealSheafSubobject i) F ≫
      quotientByIdealDescOfAnnihilated (Hom.idealSheafSubobject i) F h
  rw [← Category.assoc, π_comp_quotientByIdealToTensor,
    annihilatedTensorSheafAction_unit, π_comp_quotientByIdealDescOfAnnihilated]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem unit_comp_supportedUnitInv {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (h : idealAction (Hom.idealSheafSubobject i) F = 0) :
    (pullbackPushforwardAdjunction i).unit.app F ≫ supportedUnitInv i F h = 𝟙 F := by
  rw [← π_comp_comparison]
  rw [supportedUnitInv_eq_fixedInverse]
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact π_comp_quotientByIdealDescOfAnnihilated _ _ _

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem supportedUnitInv_comp_unit {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (h : idealAction (Hom.idealSheafSubobject i) F = 0) :
    supportedUnitInv i F h ≫ (pullbackPushforwardAdjunction i).unit.app F = 𝟙 _ := by
  rw [← π_comp_comparison]
  rw [supportedUnitInv_eq_fixedInverse]
  rw [Category.assoc, ← Category.assoc (quotientByIdealDescOfAnnihilated _ _ _),
    quotientByIdealDescOfAnnihilated_comp_π, Category.id_comp, IsIso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the supported-unit inverse among modules annihilated by the ideal. -/
theorem supportedUnitInv_naturality {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] {F G : X.Modules}
    (hF : idealAction (Hom.idealSheafSubobject i) F = 0)
    (hG : idealAction (Hom.idealSheafSubobject i) G = 0) (f : F ⟶ G) :
    (pushforward i).map ((pullback i).map f) ≫ supportedUnitInv i G hG =
      supportedUnitInv i F hF ≫ f := by
  have hn := (pullbackPushforwardAdjunction i).unit.naturality f
  change f ≫ (pullbackPushforwardAdjunction i).unit.app G =
    (pullbackPushforwardAdjunction i).unit.app F ≫
      (pushforward i).map ((pullback i).map f) at hn
  calc
    _ = (supportedUnitInv i F hF ≫ (pullbackPushforwardAdjunction i).unit.app F) ≫
        ((pushforward i).map ((pullback i).map f) ≫ supportedUnitInv i G hG) := by
      rw [supportedUnitInv_comp_unit, Category.id_comp]
    _ = supportedUnitInv i F hF ≫
        ((pullbackPushforwardAdjunction i).unit.app F ≫
          (pushforward i).map ((pullback i).map f)) ≫ supportedUnitInv i G hG := by
      simp only [Category.assoc]
    _ = supportedUnitInv i F hF ≫
        (f ≫ (pullbackPushforwardAdjunction i).unit.app G) ≫ supportedUnitInv i G hG := by
      exact congrArg (fun k ↦ supportedUnitInv i F hF ≫ k ≫ supportedUnitInv i G hG)
        hn.symm
    _ = _ := by
      simp only [Category.assoc, unit_comp_supportedUnitInv, Category.comp_id]

/-- Two quasi-coherent modules on a closed subspace with chosen pushforward
identifications to `F` admit a unique isomorphism compatible with those
identifications. -/
theorem existsUnique_iso_of_pushforward_iso {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} {F : X.Modules} (i : Z ⟶ X) [IsClosedImmersion i]
    (G G' : Z.Modules) [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (e : (pushforward i).obj G ≅ F) (e' : (pushforward i).obj G' ≅ F) :
    ∃! α : G ≅ G', ((pushforward i).mapIso α).trans e' = e :=
  sorry

end Modules

end AlgebraicGeometry.AlgebraicSpace
