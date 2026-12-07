module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.FirstOrder
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal

/-!
# The first principal-parts sequence on a ringed site

The topology-independent sequence is constructed in the presheaf owner.  This file sheafifies
that presentation and, when the canonical monoidal comparison is available, transports its left
term to the ambient tensor product `Ω(phi) ⊗ F`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open PresheafOfModules.DifferentialsConstruction

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PrincipalParts.FirstOrder

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

namespace Presentation

set_option backward.isDefEq.respectTransparency false

/-- The cotangent tensor presheaf whose sheafification presents the left term of the first
principal-parts sequence. -/
noncomputable abbrev cotangentPresheaf (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    PresheafOfModules (ringSheaf J O₂).obj :=
  PresheafOfModules.PrincipalParts.FirstOrder.cotangent phi.hom F.val

/-- The sheafification of the objectwise cotangent tensor presentation. -/
noncomputable abbrev cotangent (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) : ringedSiteModuleCategory J O₂ :=
  (moduleSheafification O₂).obj (cotangentPresheaf phi F)

/-- The sheafification of the objectwise cotangent arrow. -/
noncomputable abbrev cotangentTo (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    cotangent phi F ⟶ PrincipalParts.sheaf phi F 1 :=
  (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentTo phi.hom F.val)

end Presentation

/-- The sheafification of the objectwise principal-parts projection, followed by the canonical
recovery isomorphism for the already existing module sheaf. -/
noncomputable def projection (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    PrincipalParts.sheaf phi F 1 ⟶ F :=
  (moduleSheafification O₂).map
      (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom F.val) ≫
    (moduleSheafificationValIso O₂ F).hom

/-- Naturality of the sheafified principal-parts projection. -/
theorem projection_naturality (phi : O₁ ⟶ O₂)
    {F G : ringedSiteModuleCategory J O₂} (alpha : F ⟶ G) :
    PrincipalParts.map phi 1 alpha ≫ projection phi G = projection phi F ≫ alpha := by
  have hval : alpha.val ≫ (valRestrictionIso O₂ G).hom =
      (valRestrictionIso O₂ F).hom ≫ (moduleSheafificationRightAdjoint O₂).map alpha := by
    ext X x
    rfl
  have hsheaf : (moduleSheafification O₂).map alpha.val ≫
        (moduleSheafificationValIso O₂ G).hom =
      (moduleSheafificationValIso O₂ F).hom ≫ alpha := by
    have hc := (moduleSheafificationCounit O₂).naturality alpha
    change (moduleSheafification O₂).map ((moduleSheafificationRightAdjoint O₂).map alpha) ≫
        (moduleSheafificationCounit O₂).app G =
      (moduleSheafificationCounit O₂).app F ≫ alpha at hc
    change (moduleSheafification O₂).map alpha.val ≫
        ((moduleSheafification O₂).map (valRestrictionIso O₂ G).hom ≫
          (moduleSheafificationCounit O₂).app G) =
      ((moduleSheafification O₂).map (valRestrictionIso O₂ F).hom ≫
        (moduleSheafificationCounit O₂).app F) ≫ alpha
    rw [← Category.assoc, ← Functor.map_comp, hval, Functor.map_comp]
    simp only [Category.assoc, hc]
    rfl
  have hp := PresheafOfModules.PrincipalParts.FirstOrder.projection_naturality
    (phi := phi.hom) alpha.val
  change (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.map phi.hom F.val 1 alpha.val) ≫
      ((moduleSheafification O₂).map
          (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom G.val) ≫
        (moduleSheafificationValIso O₂ G).hom) =
    ((moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom F.val) ≫
      (moduleSheafificationValIso O₂ F).hom) ≫ alpha
  rw [← Category.assoc, ← Functor.map_comp]
  calc
    _ = (moduleSheafification O₂).map
          (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom F.val ≫
            alpha.val) ≫ (moduleSheafificationValIso O₂ G).hom :=
      congrArg (fun f => (moduleSheafification O₂).map f ≫
        (moduleSheafificationValIso O₂ G).hom) hp
    _ = _ := by
      rw [Functor.map_comp, Category.assoc, hsheaf, Category.assoc]

namespace Presentation

/-- The two arrows of the sheafified presentation compose to zero. -/
theorem zero (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    cotangentTo phi F ≫ projection phi F = 0 := by
  have h := congrArg (fun f => (moduleSheafification O₂).map f ≫
      (moduleSheafificationValIso O₂ F).hom)
      (PresheafOfModules.PrincipalParts.FirstOrder.zero
        (O₁ := O₁.obj) (O₂ := O₂.obj) phi.hom F.val)
  change ((moduleSheafification O₂).map
      (PresheafOfModules.PrincipalParts.FirstOrder.cotangentTo phi.hom F.val) ≫
    (moduleSheafification O₂).map
      (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom F.val)) ≫
      (moduleSheafificationValIso O₂ F).hom = 0
  rw [← Functor.map_comp]
  calc
    _ = (moduleSheafification O₂).map 0 ≫
        (moduleSheafificationValIso O₂ F).hom := h
    _ = 0 := by simp

/-- The first principal-parts short complex in its sheafified cotangent presentation. -/
noncomputable def sequence (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    ShortComplex (ringedSiteModuleCategory J O₂) :=
  ShortComplex.mk (cotangentTo phi F) (projection phi F) (zero phi F)

section PresentationFunctoriality

variable {F G H : ringedSiteModuleCategory J O₂}

/-- The sheafified morphism on cotangent presentations induced by a module-sheaf morphism. -/
noncomputable abbrev cotangentMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangent phi F ⟶ cotangent phi G :=
  (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap phi.hom alpha.val)

/-- Naturality of the sheafified cotangent-presentation arrow. -/
theorem cotangentTo_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangentMap phi alpha ≫ cotangentTo phi G =
      cotangentTo phi F ≫ PrincipalParts.map phi 1 alpha := by
  change (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap phi.hom alpha.val) ≫
      (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.FirstOrder.cotangentTo phi.hom G.val) =
    (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.FirstOrder.cotangentTo phi.hom F.val) ≫
      (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.map phi.hom F.val 1 alpha.val)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentTo_naturality
      (phi := phi.hom) alpha.val)

/-- The morphism between sheafified-presentation sequences induced by a module-sheaf morphism. -/
noncomputable def sequenceMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    sequence phi F ⟶ sequence phi G :=
  ShortComplex.Hom.mk (cotangentMap phi alpha) (PrincipalParts.map phi 1 alpha) alpha
    (cotangentTo_naturality phi alpha) (projection_naturality phi alpha)

/-- Presentation-sequence functoriality preserves identity morphisms. -/
@[simp]
theorem sequenceMap_id (phi : O₁ ⟶ O₂) :
    sequenceMap phi (𝟙 F) = 𝟙 (sequence phi F) := by
  apply ShortComplex.hom_ext
  · change cotangentMap phi (𝟙 F) = 𝟙 (cotangent phi F)
    have h := congrArg (moduleSheafification O₂).map
      (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap_id
        (O₁ := O₁.obj) (O₂ := O₂.obj) phi.hom (F := F.val))
    unfold cotangentMap
    rw [show ((𝟙 F : F ⟶ F).val) = 𝟙 F.val by rfl]
    rw [← (moduleSheafification O₂).map_id]
    exact h
  · change PrincipalParts.map phi 1 (𝟙 F) = 𝟙 (PrincipalParts.sheaf phi F 1)
    exact PrincipalParts.map_id phi 1
  · rfl

/-- Presentation-sequence functoriality preserves composition. -/
@[simp]
theorem sequenceMap_comp (phi : O₁ ⟶ O₂)
    (alpha : F ⟶ G) (beta : G ⟶ H) :
    sequenceMap phi (alpha ≫ beta) = sequenceMap phi alpha ≫ sequenceMap phi beta := by
  apply ShortComplex.hom_ext
  · change cotangentMap phi (alpha ≫ beta) = cotangentMap phi alpha ≫ cotangentMap phi beta
    have h := congrArg (moduleSheafification O₂).map
      (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap_comp
        (O₁ := O₁.obj) (O₂ := O₂.obj) phi.hom alpha.val beta.val)
    unfold cotangentMap
    rw [show ((alpha ≫ beta : F ⟶ H).val) = alpha.val ≫ beta.val by rfl]
    rw [← Functor.map_comp]
    exact h
  · change PrincipalParts.map phi 1 (alpha ≫ beta) =
      PrincipalParts.map phi 1 alpha ≫ PrincipalParts.map phi 1 beta
    exact PrincipalParts.map_comp phi 1 alpha beta
  · rfl

/-- The cotangent-presentation map preserves identity morphisms. -/
@[simp]
theorem cotangentMap_id (phi : O₁ ⟶ O₂) :
    cotangentMap phi (𝟙 F) = 𝟙 (cotangent phi F) := by
  have h := congrArg (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap_id
      (O₁ := O₁.obj) (O₂ := O₂.obj) phi.hom (F := F.val))
  unfold cotangentMap
  rw [show ((𝟙 F : F ⟶ F).val) = 𝟙 F.val by rfl]
  rw [← (moduleSheafification O₂).map_id]
  exact h

/-- The cotangent-presentation map preserves composition. -/
@[simp]
theorem cotangentMap_comp (phi : O₁ ⟶ O₂)
    (alpha : F ⟶ G) (beta : G ⟶ H) :
    cotangentMap phi (alpha ≫ beta) = cotangentMap phi alpha ≫ cotangentMap phi beta := by
  have h := congrArg (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap_comp
      (O₁ := O₁.obj) (O₂ := O₂.obj) phi.hom alpha.val beta.val)
  unfold cotangentMap
  rw [show ((alpha ≫ beta : F ⟶ H).val) = alpha.val ≫ beta.val by rfl]
  rw [← Functor.map_comp]
  exact h

/-- Sheafified cotangent presentations form a functor in the module sheaf. -/
noncomputable def cotangentFunctor (phi : O₁ ⟶ O₂) :
    ringedSiteModuleCategory J O₂ ⥤ ringedSiteModuleCategory J O₂ where
  obj F := cotangent phi F
  map alpha := cotangentMap phi alpha
  map_id F := cotangentMap_id phi
  map_comp alpha beta := cotangentMap_comp phi alpha beta

/-- The sheafified-presentation first-principal-parts sequence is functorial in the module
sheaf. -/
noncomputable def sequenceFunctor (phi : O₁ ⟶ O₂) :
    ringedSiteModuleCategory J O₂ ⥤ ShortComplex (ringedSiteModuleCategory J O₂) where
  obj F := sequence phi F
  map alpha := sequenceMap phi alpha
  map_id F := sequenceMap_id phi
  map_comp alpha beta := sequenceMap_comp phi alpha beta

end PresentationFunctoriality

/-- Under exact module sheafification, the sheafified-presentation first-principal-parts
sequence is short exact. -/
theorem shortExact [HasSheafify J AddCommGrpCat.{max u v}]
    (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (sequence phi F).ShortExact := by
  have h := moduleSheafificationExact O₂
  letI : PreservesFiniteLimits (moduleSheafification O₂) := h.1
  letI : PreservesFiniteColimits (moduleSheafification O₂) := h.2
  letI : (moduleSheafification O₂).PreservesZeroMorphisms := by infer_instance
  let M : PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm O₂.obj) ⥤
      ringedSiteModuleCategory J O₂ := moduleSheafification O₂
  letI : PreservesFiniteLimits M := by
    dsimp [M]
    exact h.1
  letI : PreservesFiniteColimits M := by
    dsimp [M]
    exact h.2
  letI : M.PreservesZeroMorphisms := by infer_instance
  let e : ((PresheafOfModules.PrincipalParts.FirstOrder.sequence phi.hom F.val).map M) ≅
      sequence phi F :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (moduleSheafificationValIso O₂ F)
      (by rfl)
      (by
        dsimp [M]
        change (𝟙 _ ≫
          ((moduleSheafification O₂).map
            (PresheafOfModules.PrincipalParts.FirstOrder.projection phi.hom F.val) ≫
            (moduleSheafificationValIso O₂ F).hom)) = _
        exact Category.id_comp _)
  exact ShortComplex.shortExact_of_iso e
    ((PresheafOfModules.PrincipalParts.FirstOrder.shortExact phi.hom F.val).map_of_exact M)

end Presentation

section CanonicalTensor

/-- The canonical cotangent tensor `Ω(phi) ⊗[O₂] F` in the ambient monoidal category of module
sheaves. -/
noncomputable abbrev cotangentTensor (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) : ringedSiteModuleCategory J O₂ :=
  moduleTensor (relativeDifferentials phi) F

/-- The monoidal sheafification comparison identifies the canonical cotangent tensor with its
objectwise presentation. -/
noncomputable def cotangentComparison (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    cotangentTensor phi F ≅ Presentation.cotangent phi F :=
  tensorIso (Iso.refl (relativeDifferentials phi))
      (moduleSheafificationValIso O₂ F).symm ≪≫
    ModuleSheafification.tensorIso O₂ (relativeDifferentials' phi.hom) F.val

/-- The canonical cotangent arrow in the first principal-parts sequence. -/
noncomputable def cotangentTo (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    cotangentTensor phi F ⟶ PrincipalParts.sheaf phi F 1 :=
  (cotangentComparison phi F).hom ≫ Presentation.cotangentTo phi F

/-- The canonical cotangent and projection arrows compose to zero. -/
theorem zero (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    cotangentTo phi F ≫ projection phi F = 0 := by
  unfold cotangentTo
  simp [Category.assoc, Presentation.zero]

/-- The canonical first principal-parts short complex
`Ω(phi) ⊗[O₂] F ⟶ P¹(phi, F) ⟶ F`. -/
@[stacks 09CW "principal-parts sequence", stacks 0G3V "principal-parts sequence"]
noncomputable def sequence (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    ShortComplex (ringedSiteModuleCategory J O₂) :=
  ShortComplex.mk (cotangentTo phi F) (projection phi F) (zero phi F)

section Functoriality

variable {F G H : ringedSiteModuleCategory J O₂}

/-- The morphism on canonical cotangent tensors induced by a module-sheaf morphism. -/
noncomputable abbrev cotangentMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangentTensor phi F ⟶ cotangentTensor phi G :=
  moduleTensorMap (𝟙 (relativeDifferentials phi)) alpha

/-- Cotangent tensor functoriality preserves identity morphisms. -/
@[simp]
theorem cotangentMap_id (phi : O₁ ⟶ O₂) :
    cotangentMap phi (𝟙 F) = 𝟙 (cotangentTensor phi F) := by
  exact MonoidalCategory.id_tensorHom_id _ _

/-- Cotangent tensor functoriality preserves composition. -/
@[simp]
theorem cotangentMap_comp (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) (beta : G ⟶ H) :
    cotangentMap phi (alpha ≫ beta) = cotangentMap phi alpha ≫ cotangentMap phi beta := by
  exact (MonoidalCategory.tensorHom_comp_tensorHom (𝟙 _) alpha (𝟙 _) beta).symm

/-- Tensoring with `Ω(phi)` defines an endofunctor on module sheaves. -/
noncomputable def cotangentFunctor (phi : O₁ ⟶ O₂) :
    ringedSiteModuleCategory J O₂ ⥤ ringedSiteModuleCategory J O₂ where
  obj F := cotangentTensor phi F
  map alpha := cotangentMap phi alpha
  map_id F := cotangentMap_id phi
  map_comp alpha beta := cotangentMap_comp phi alpha beta

/-- The comparison from canonical cotangent tensors to their sheafified presentations is natural
in the module sheaf. -/
theorem cotangentComparison_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangentMap phi alpha ≫ (cotangentComparison phi G).hom =
      (cotangentComparison phi F).hom ≫ Presentation.cotangentMap phi alpha := by
  have hval : alpha.val ≫ (valRestrictionIso O₂ G).hom =
      (valRestrictionIso O₂ F).hom ≫
        (moduleSheafificationRightAdjoint O₂).map alpha := by
    ext X x
    rfl
  have hsheaf : (moduleSheafification O₂).map alpha.val ≫
        (moduleSheafificationValIso O₂ G).hom =
      (moduleSheafificationValIso O₂ F).hom ≫ alpha := by
    have hc := (moduleSheafificationCounit O₂).naturality alpha
    change (moduleSheafification O₂).map
          ((moduleSheafificationRightAdjoint O₂).map alpha) ≫
        (moduleSheafificationCounit O₂).app G =
      (moduleSheafificationCounit O₂).app F ≫ alpha at hc
    change (moduleSheafification O₂).map alpha.val ≫
        ((moduleSheafification O₂).map (valRestrictionIso O₂ G).hom ≫
          (moduleSheafificationCounit O₂).app G) =
      ((moduleSheafification O₂).map (valRestrictionIso O₂ F).hom ≫
        (moduleSheafificationCounit O₂).app F) ≫ alpha
    rw [← Category.assoc, ← Functor.map_comp, hval, Functor.map_comp]
    simp only [Category.assoc, hc]
    rfl
  have hinv : alpha ≫ (moduleSheafificationValIso O₂ G).inv =
      (moduleSheafificationValIso O₂ F).inv ≫
        (moduleSheafification O₂).map alpha.val := by
    apply (cancel_mono (moduleSheafificationValIso O₂ G).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hsheaf]
    simp
  have htensor :
      (𝟙 (relativeDifferentials phi) ⊗ₘ alpha) ≫
          (𝟙 (relativeDifferentials phi) ⊗ₘ
            (moduleSheafificationValIso O₂ G).inv) =
        (𝟙 (relativeDifferentials phi) ⊗ₘ
            (moduleSheafificationValIso O₂ F).inv) ≫
          (𝟙 (relativeDifferentials phi) ⊗ₘ
            (moduleSheafification O₂).map alpha.val) := by
    simpa only [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id] using
      congrArg (fun f => (𝟙 (relativeDifferentials phi)) ⊗ₘ f) hinv
  unfold cotangentComparison
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
    Iso.symm_hom]
  change (𝟙 (relativeDifferentials phi) ⊗ₘ alpha) ≫
      (𝟙 (relativeDifferentials phi) ⊗ₘ (moduleSheafificationValIso O₂ G).inv) ≫
        (ModuleSheafification.tensorIso O₂ (relativeDifferentials' phi.hom) G.val).hom =
    (𝟙 (relativeDifferentials phi) ⊗ₘ (moduleSheafificationValIso O₂ F).inv) ≫
        (ModuleSheafification.tensorIso O₂ (relativeDifferentials' phi.hom) F.val).hom ≫
      (moduleSheafification O₂).map
        (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap phi.hom alpha.val)
  rw [← Category.assoc, htensor]
  rw [Category.assoc]
  have hμ := Functor.LaxMonoidal.μ_natural (moduleSheafification O₂)
    (𝟙 (relativeDifferentials' phi.hom)) alpha.val
  have hsid := (moduleSheafification O₂).map_id (relativeDifferentials' phi.hom)
  rw [← hsid]
  have hμG :
      (ModuleSheafification.tensorIso O₂ (relativeDifferentials' phi.hom) G.val).hom =
        Functor.LaxMonoidal.μ (moduleSheafification O₂)
          (relativeDifferentials' phi.hom) G.val := rfl
  have hμF :
      (ModuleSheafification.tensorIso O₂ (relativeDifferentials' phi.hom) F.val).hom =
        Functor.LaxMonoidal.μ (moduleSheafification O₂)
          (relativeDifferentials' phi.hom) F.val := rfl
  rw [hμG, hμF]
  calc
    _ = ((moduleSheafification O₂).map
          (𝟙 (relativeDifferentials' phi.hom)) ⊗ₘ
          (moduleSheafificationValIso O₂ F).inv) ≫
        (Functor.LaxMonoidal.μ (moduleSheafification O₂)
            (relativeDifferentials' phi.hom) F.val ≫
          (moduleSheafification O₂).map
            (𝟙 (relativeDifferentials' phi.hom) ⊗ₘ alpha.val)) := by
      exact congrArg (fun f =>
        ((moduleSheafification O₂).map (𝟙 (relativeDifferentials' phi.hom)) ⊗ₘ
          (moduleSheafificationValIso O₂ F).inv) ≫ f) hμ
    _ = _ := by rfl

namespace CotangentComparison

/-- The inverse cotangent comparison is natural in the module sheaf. -/
@[stacks 09CW "inverse cotangent presentation comparison naturality",
  stacks 0G3V "inverse cotangent presentation comparison naturality"]
theorem inv_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    Presentation.cotangentMap phi alpha ≫ (cotangentComparison phi G).inv =
      (cotangentComparison phi F).inv ≫ cotangentMap phi alpha := by
  apply (cancel_mono (cotangentComparison phi G).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cotangentComparison_naturality]
  simp

/-- The forward cotangent comparisons form a natural transformation. -/
@[stacks 09CW "forward cotangent presentation comparison natural transformation",
  stacks 0G3V "forward cotangent presentation comparison natural transformation"]
noncomputable def natTrans (phi : O₁ ⟶ O₂) :
    cotangentFunctor phi ⟶ Presentation.cotangentFunctor phi where
  app F := (cotangentComparison phi F).hom
  naturality _ _ alpha := cotangentComparison_naturality phi alpha

/-- The inverse cotangent comparisons form the inverse natural transformation. -/
@[stacks 09CW "inverse cotangent presentation comparison natural transformation",
  stacks 0G3V "inverse cotangent presentation comparison natural transformation"]
noncomputable def invNatTrans (phi : O₁ ⟶ O₂) :
    Presentation.cotangentFunctor phi ⟶ cotangentFunctor phi where
  app F := (cotangentComparison phi F).inv
  naturality _ _ alpha := inv_naturality phi alpha

/-- A component of the forward cotangent comparison is the objectwise forward map. -/
@[simp, stacks 09CW "forward cotangent presentation comparison component",
  stacks 0G3V "forward cotangent presentation comparison component"]
theorem natTrans_app (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (natTrans phi).app F = (cotangentComparison phi F).hom := rfl

/-- A component of the inverse cotangent comparison is the objectwise inverse map. -/
@[simp, stacks 09CW "inverse cotangent presentation comparison component",
  stacks 0G3V "inverse cotangent presentation comparison component"]
theorem invNatTrans_app (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (invNatTrans phi).app F = (cotangentComparison phi F).inv := rfl

/-- The forward cotangent comparison followed by its inverse is the identity. -/
@[simp, stacks 09CW "cotangent presentation comparison forward-inverse law",
  stacks 0G3V "cotangent presentation comparison forward-inverse law"]
theorem hom_inv_id (phi : O₁ ⟶ O₂) :
    natTrans phi ≫ invNatTrans phi = 𝟙 _ := by
  refine NatTrans.ext (funext fun F => ?_)
  exact (cotangentComparison phi F).hom_inv_id

/-- The inverse cotangent comparison followed by its forward map is the identity. -/
@[simp, stacks 09CW "cotangent presentation comparison inverse-forward law",
  stacks 0G3V "cotangent presentation comparison inverse-forward law"]
theorem inv_hom_id (phi : O₁ ⟶ O₂) :
    invNatTrans phi ≫ natTrans phi = 𝟙 _ := by
  refine NatTrans.ext (funext fun F => ?_)
  exact (cotangentComparison phi F).inv_hom_id

end CotangentComparison

/-- The canonical cotangent-tensor functor is naturally isomorphic to the sheafified
presentation functor. -/
@[stacks 09CW "cotangent presentation comparison",
  stacks 0G3V "cotangent presentation comparison"]
noncomputable def cotangentComparisonNatIso (phi : O₁ ⟶ O₂) :
    cotangentFunctor phi ≅ Presentation.cotangentFunctor phi :=
  { hom := CotangentComparison.natTrans phi
    inv := CotangentComparison.invNatTrans phi
    hom_inv_id := CotangentComparison.hom_inv_id phi
    inv_hom_id := CotangentComparison.inv_hom_id phi }

/-- The forward natural transformation of `cotangentComparisonNatIso` is explicit. -/
@[simp, stacks 09CW "cotangent presentation comparison natural isomorphism hom",
  stacks 0G3V "cotangent presentation comparison natural isomorphism hom"]
theorem cotangentComparisonNatIso_hom (phi : O₁ ⟶ O₂) :
    (cotangentComparisonNatIso phi).hom = CotangentComparison.natTrans phi := rfl

/-- The inverse natural transformation of `cotangentComparisonNatIso` is explicit. -/
@[simp, stacks 09CW "cotangent presentation comparison natural isomorphism inverse",
  stacks 0G3V "cotangent presentation comparison natural isomorphism inverse"]
theorem cotangentComparisonNatIso_inv (phi : O₁ ⟶ O₂) :
    (cotangentComparisonNatIso phi).inv = CotangentComparison.invNatTrans phi := rfl

/-- The component of the cotangent comparison natural isomorphism is the canonical objectwise
comparison. -/
@[simp]
theorem cotangentComparisonNatIso_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (cotangentComparisonNatIso phi).app F = cotangentComparison phi F := by
  apply Iso.ext
  rfl

/-- The forward component of the cotangent comparison natural isomorphism is the forward
objectwise comparison. -/
@[simp]
theorem cotangentComparisonNatIso_hom_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (cotangentComparisonNatIso phi).hom.app F = (cotangentComparison phi F).hom := rfl

/-- The inverse component of the cotangent comparison natural isomorphism is the inverse
objectwise comparison. -/
@[simp]
theorem cotangentComparisonNatIso_inv_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (cotangentComparisonNatIso phi).inv.app F = (cotangentComparison phi F).inv := rfl

/-- Naturality of the canonical cotangent arrow. -/
theorem cotangentTo_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangentMap phi alpha ≫ cotangentTo phi G =
      cotangentTo phi F ≫ PrincipalParts.map phi 1 alpha := by
  unfold cotangentTo
  rw [← Category.assoc, cotangentComparison_naturality]
  rw [Category.assoc, Presentation.cotangentTo_naturality]
  simp [Category.assoc]

/-- The canonical cotangent arrows form a natural transformation into first principal parts. -/
noncomputable def cotangentToNatTrans (phi : O₁ ⟶ O₂) :
    cotangentFunctor phi ⟶ PrincipalParts.functor phi 1 where
  app F := cotangentTo phi F
  naturality F G alpha := cotangentTo_naturality phi alpha

/-- The first-principal-parts projections form a natural transformation to the identity
functor. -/
noncomputable def projectionNatTrans (phi : O₁ ⟶ O₂) :
    PrincipalParts.functor phi 1 ⟶ 𝟭 (ringedSiteModuleCategory J O₂) where
  app F := projection phi F
  naturality F G alpha := projection_naturality phi alpha

/-- The functorial morphism of canonical first-principal-parts short complexes. -/
noncomputable def sequenceMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    sequence phi F ⟶ sequence phi G :=
  ShortComplex.Hom.mk (cotangentMap phi alpha) (PrincipalParts.map phi 1 alpha) alpha
    (cotangentTo_naturality phi alpha) (projection_naturality phi alpha)

/-- Canonical sequence functoriality preserves identity morphisms. -/
@[simp]
theorem sequenceMap_id (phi : O₁ ⟶ O₂) :
    sequenceMap phi (𝟙 F) = 𝟙 (sequence phi F) := by
  apply ShortComplex.hom_ext
  · exact cotangentMap_id phi
  · exact PrincipalParts.map_id phi 1
  · rfl

/-- Canonical sequence functoriality preserves composition. -/
@[simp]
theorem sequenceMap_comp (phi : O₁ ⟶ O₂)
    (alpha : F ⟶ G) (beta : G ⟶ H) :
    sequenceMap phi (alpha ≫ beta) = sequenceMap phi alpha ≫ sequenceMap phi beta := by
  apply ShortComplex.hom_ext
  · exact cotangentMap_comp phi alpha beta
  · exact PrincipalParts.map_comp phi 1 alpha beta
  · rfl

/-- The canonical first-principal-parts sequence is functorial in the module sheaf. -/
noncomputable def sequenceFunctor (phi : O₁ ⟶ O₂) :
    ringedSiteModuleCategory J O₂ ⥤ ShortComplex (ringedSiteModuleCategory J O₂) where
  obj F := sequence phi F
  map alpha := sequenceMap phi alpha
  map_id F := sequenceMap_id phi
  map_comp alpha beta := sequenceMap_comp phi alpha beta

/-- The cotangent comparison intertwines the left arrows of the canonical and presentation
first-principal-parts sequences. -/
theorem sequenceIso_comm₁₂ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (cotangentComparison phi F).hom ≫ (Presentation.sequence phi F).f =
      (sequence phi F).f ≫ (Iso.refl (PrincipalParts.sheaf phi F 1)).hom := by
  simp [sequence, Presentation.sequence, cotangentTo, Category.assoc]

/-- The identity comparisons on the middle and right terms intertwine the projection arrows of
the canonical and presentation first-principal-parts sequences. -/
theorem sequenceIso_comm₂₃ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (Iso.refl (PrincipalParts.sheaf phi F 1)).hom ≫
        (Presentation.sequence phi F).g =
      (sequence phi F).g ≫ (Iso.refl F).hom := by
  simp [sequence, Presentation.sequence, projection, Category.assoc]

/-- The canonical and sheafified-presentation first-principal-parts sequences are isomorphic;
only their cotangent terms require a nonidentity comparison. -/
@[stacks 09CW "presentation sequence comparison",
  stacks 0G3V "presentation sequence comparison"]
noncomputable def sequenceIso (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    sequence phi F ≅ Presentation.sequence phi F :=
  ShortComplex.isoMk (cotangentComparison phi F)
    (Iso.refl (PrincipalParts.sheaf phi F 1)) (Iso.refl F)
    (sequenceIso_comm₁₂ phi F) (sequenceIso_comm₂₃ phi F)

/-- The forward comparison of first-principal-parts sequences has the canonical cotangent
comparison as its left component. -/
@[simp]
theorem sequenceIso_hom_τ₁ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).hom.τ₁ = (cotangentComparison phi F).hom := rfl

/-- The forward comparison of first-principal-parts sequences is the identity on the middle
principal-parts sheaf. -/
@[simp]
theorem sequenceIso_hom_τ₂ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).hom.τ₂ = 𝟙 (PrincipalParts.sheaf phi F 1) := rfl

/-- The forward comparison of first-principal-parts sequences is the identity on the original
module sheaf. -/
@[simp]
theorem sequenceIso_hom_τ₃ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).hom.τ₃ = 𝟙 F := rfl

/-- The inverse comparison of first-principal-parts sequences has the inverse cotangent
comparison as its left component. -/
@[simp]
theorem sequenceIso_inv_τ₁ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).inv.τ₁ = (cotangentComparison phi F).inv := rfl

/-- The inverse comparison of first-principal-parts sequences is the identity on the middle
principal-parts sheaf. -/
@[simp]
theorem sequenceIso_inv_τ₂ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).inv.τ₂ = 𝟙 (PrincipalParts.sheaf phi F 1) := rfl

/-- The inverse comparison of first-principal-parts sequences is the identity on the original
module sheaf. -/
@[simp]
theorem sequenceIso_inv_τ₃ (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceIso phi F).inv.τ₃ = 𝟙 F := rfl

/-- The objectwise sequence comparisons are natural in the module sheaf. -/
theorem sequenceIso_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    sequenceMap phi alpha ≫ (sequenceIso phi G).hom =
      (sequenceIso phi F).hom ≫ Presentation.sequenceMap phi alpha := by
  apply ShortComplex.hom_ext
  · exact cotangentComparison_naturality phi alpha
  · change PrincipalParts.map phi 1 alpha ≫ 𝟙 _ = 𝟙 _ ≫ PrincipalParts.map phi 1 alpha
    simp
  · change alpha ≫ 𝟙 G = 𝟙 F ≫ alpha
    simp

namespace SequenceComparison

/-- The inverse presentation-sequence comparison is natural in the module sheaf. -/
@[stacks 09CW "inverse presentation sequence comparison naturality",
  stacks 0G3V "inverse presentation sequence comparison naturality"]
theorem inv_naturality (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    Presentation.sequenceMap phi alpha ≫ (sequenceIso phi G).inv =
      (sequenceIso phi F).inv ≫ sequenceMap phi alpha := by
  apply ShortComplex.hom_ext
  · exact CotangentComparison.inv_naturality phi alpha
  · change PrincipalParts.map phi 1 alpha ≫ 𝟙 _ = 𝟙 _ ≫ PrincipalParts.map phi 1 alpha
    simp
  · change alpha ≫ 𝟙 G = 𝟙 F ≫ alpha
    simp

/-- The forward presentation-sequence comparisons form a natural transformation. -/
@[stacks 09CW "forward presentation sequence comparison natural transformation",
  stacks 0G3V "forward presentation sequence comparison natural transformation"]
noncomputable def natTrans (phi : O₁ ⟶ O₂) :
    sequenceFunctor phi ⟶ Presentation.sequenceFunctor phi where
  app F := (sequenceIso phi F).hom
  naturality _ _ alpha := sequenceIso_naturality phi alpha

/-- The inverse presentation-sequence comparisons form the inverse natural transformation. -/
@[stacks 09CW "inverse presentation sequence comparison natural transformation",
  stacks 0G3V "inverse presentation sequence comparison natural transformation"]
noncomputable def invNatTrans (phi : O₁ ⟶ O₂) :
    Presentation.sequenceFunctor phi ⟶ sequenceFunctor phi where
  app F := (sequenceIso phi F).inv
  naturality _ _ alpha := inv_naturality phi alpha

/-- A component of the forward presentation-sequence comparison is the objectwise forward map. -/
@[simp, stacks 09CW "forward presentation sequence comparison component",
  stacks 0G3V "forward presentation sequence comparison component"]
theorem natTrans_app (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (natTrans phi).app F = (sequenceIso phi F).hom := rfl

/-- A component of the inverse presentation-sequence comparison is the objectwise inverse map. -/
@[simp, stacks 09CW "inverse presentation sequence comparison component",
  stacks 0G3V "inverse presentation sequence comparison component"]
theorem invNatTrans_app (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (invNatTrans phi).app F = (sequenceIso phi F).inv := rfl

/-- The forward presentation-sequence comparison followed by its inverse is the identity. -/
@[simp, stacks 09CW "presentation sequence comparison forward-inverse law",
  stacks 0G3V "presentation sequence comparison forward-inverse law"]
theorem hom_inv_id (phi : O₁ ⟶ O₂) :
    natTrans phi ≫ invNatTrans phi = 𝟙 _ := by
  refine NatTrans.ext (funext fun F => ?_)
  exact (sequenceIso phi F).hom_inv_id

/-- The inverse presentation-sequence comparison followed by its forward map is the identity. -/
@[simp, stacks 09CW "presentation sequence comparison inverse-forward law",
  stacks 0G3V "presentation sequence comparison inverse-forward law"]
theorem inv_hom_id (phi : O₁ ⟶ O₂) :
    invNatTrans phi ≫ natTrans phi = 𝟙 _ := by
  refine NatTrans.ext (funext fun F => ?_)
  exact (sequenceIso phi F).inv_hom_id

end SequenceComparison

/-- The canonical first-principal-parts sequence functor is naturally isomorphic to its
sheafified-presentation model. -/
@[stacks 09CW "natural presentation sequence comparison",
  stacks 0G3V "natural presentation sequence comparison"]
noncomputable def sequenceNatIso (phi : O₁ ⟶ O₂) :
    sequenceFunctor phi ≅ Presentation.sequenceFunctor phi :=
  { hom := SequenceComparison.natTrans phi
    inv := SequenceComparison.invNatTrans phi
    hom_inv_id := SequenceComparison.hom_inv_id phi
    inv_hom_id := SequenceComparison.inv_hom_id phi }

/-- The forward natural transformation of `sequenceNatIso` is explicit. -/
@[simp, stacks 09CW "presentation sequence comparison natural isomorphism hom",
  stacks 0G3V "presentation sequence comparison natural isomorphism hom"]
theorem sequenceNatIso_hom (phi : O₁ ⟶ O₂) :
    (sequenceNatIso phi).hom = SequenceComparison.natTrans phi := rfl

/-- The inverse natural transformation of `sequenceNatIso` is explicit. -/
@[simp, stacks 09CW "presentation sequence comparison natural isomorphism inverse",
  stacks 0G3V "presentation sequence comparison natural isomorphism inverse"]
theorem sequenceNatIso_inv (phi : O₁ ⟶ O₂) :
    (sequenceNatIso phi).inv = SequenceComparison.invNatTrans phi := rfl

/-- The component of the natural sequence comparison is the objectwise sequence isomorphism. -/
@[simp]
theorem sequenceNatIso_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceNatIso phi).app F = sequenceIso phi F := by
  apply Iso.ext
  rfl

/-- The forward component of the natural sequence comparison is the forward objectwise
comparison. -/
@[simp]
theorem sequenceNatIso_hom_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceNatIso phi).hom.app F = (sequenceIso phi F).hom := rfl

/-- The inverse component of the natural sequence comparison is the inverse objectwise
comparison. -/
@[simp]
theorem sequenceNatIso_inv_app (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    (sequenceNatIso phi).inv.app F = (sequenceIso phi F).inv := rfl

end Functoriality

/-- The left object of the canonical first-principal-parts sequence is `Ω(phi) ⊗[O₂] F`. -/
@[simp]
theorem sequence_X₁ (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (sequence phi F).X₁ = cotangentTensor phi F := rfl

/-- The middle object of the canonical first-principal-parts sequence is the first
principal-parts sheaf. -/
@[simp]
theorem sequence_X₂ (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (sequence phi F).X₂ = PrincipalParts.sheaf phi F 1 := rfl

/-- The right object of the canonical first-principal-parts sequence is the original module
sheaf. -/
@[simp]
theorem sequence_X₃ (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (sequence phi F).X₃ = F := rfl

/-- The canonical functorial first-principal-parts sequence is short
exact. -/
@[stacks 09CW "short exact", stacks 0G3V "short exact"]
theorem shortExact [HasSheafify J AddCommGrpCat.{max u v}]
    (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) :
    (sequence phi F).ShortExact := by
  exact ShortComplex.shortExact_of_iso (sequenceIso phi F).symm
    (Presentation.shortExact phi F)

end CanonicalTensor

end SheafOfModules.RingedSite.PrincipalParts.FirstOrder
