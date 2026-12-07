module

public import ReasLib.CategoryTheory.Filtration.KernelCokernel

/-!
# Universal Properties of Filtered Kernels and Cokernels

The induced filtration on a kernel and the quotient filtration on a cokernel retain the expected
universal properties in the category of filtered objects. This file exposes the canonical lifts,
descents, computation rules, and selected limit and colimit models with no abelian hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C]
variable {X Y Z : DecreasingFilteredObject C}

section Cokernel

variable [HasZeroMorphisms C] [HasImages C] [HasCokernels C]

/-- The ambient morphism underlying descent through a filtered cokernel. -/
noncomputable abbrev cokernelDescHom (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    (cokernel f).obj ⟶ Z.obj :=
  Limits.cokernel.desc f.hom g.hom (hom_comp_eq_zero f g hfg)

/-- Two morphisms out of a filtered cokernel agree when they agree after the projection. -/
theorem cokernel_hom_ext (f : X ⟶ Y) {g h : cokernel f ⟶ Z}
    (w : toCokernel f ≫ g = toCokernel f ≫ h) : g = h := by
  apply Hom.ext
  apply (cancel_epi (Limits.cokernel.π f.hom)).1
  exact congrArg (fun k : Y ⟶ Z => k.hom) w

set_option backward.isDefEq.respectTransparency false in
/-- Descent through the ambient cokernel preserves the quotient filtration when commutative
squares induce morphisms on images. -/
theorem cokernelDesc_preserves [HasImageMaps C]
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (p : ℤ) :
    (Z.filtration p).Factors
      (((cokernel f).filtration p).arrow ≫ cokernelDescHom f g hfg) := by
  let t := (Y.filtration.stage p).arrow ≫ Limits.cokernel.π f.hom
  let sq : Arrow.mk t ⟶ Arrow.mk (Z.filtration.stage p).arrow :=
    Arrow.homMk (g.stageMap p) (cokernelDescHom f g hfg) (by
      change g.stageMap p ≫ (Z.filtration.stage p).arrow =
        ((Y.filtration.stage p).arrow ≫ Limits.cokernel.π f.hom) ≫
          Limits.cokernel.desc f.hom g.hom (hom_comp_eq_zero f g hfg)
      rw [stageMap_arrow, Category.assoc, Limits.cokernel.π_desc])
  let F := Subobject.imageFactorisation (Limits.cokernel.π f.hom) (Y.filtration.stage p)
  apply (Subobject.factors_iff _ _).2
  refine ⟨F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫
      image.lift (MonoFactorisation.self (Z.filtration.stage p).arrow), ?_⟩
  change (F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫
      image.lift (MonoFactorisation.self (Z.filtration.stage p).arrow)) ≫
        (Z.filtration.stage p).arrow = F.F.m ≫ cokernelDescHom f g hfg
  simp only [Category.assoc]
  change F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫
      image.lift (MonoFactorisation.self (Z.filtration.stage p).arrow) ≫
        (MonoFactorisation.self (Z.filtration.stage p).arrow).m = _
  rw [image.lift_fac]
  change F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫ image.ι (Z.filtration.stage p).arrow = _
  erw [(HasImageMap.imageMap sq).map_ι]
  rw [← Category.assoc]
  exact F.isImage.lift_fac (Image.monoFactorisation t) =≫ cokernelDescHom f g hfg

variable [HasImageMaps C]

/-- The canonical filtered descent of a morphism annihilating `f`. -/
noncomputable def cokernelDesc (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    cokernel f ⟶ Z where
  hom := cokernelDescHom f g hfg
  preserves := cokernelDesc_preserves f g hfg

/-- The underlying map of the filtered cokernel descent is the ambient cokernel descent. -/
@[simp]
theorem cokernelDesc_hom (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    (cokernelDesc f g hfg).hom = cokernelDescHom f g hfg := rfl

/-- Composing the filtered cokernel projection with its canonical descent recovers the original
morphism. -/
@[reassoc (attr := simp)]
theorem toCokernel_cokernelDesc (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    toCokernel f ≫ cokernelDesc f g hfg = g := by
  apply Hom.ext
  exact Limits.cokernel.π_desc _ _ _

/-- Postcomposing a filtered cokernel descent agrees with the descent of the postcomposite. -/
theorem cokernelDesc_comp {W : DecreasingFilteredObject C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) (h : Z ⟶ W)
    (hfgh : f ≫ (g ≫ h) = 0) :
    cokernelDesc f g hfg ≫ h = cokernelDesc f (g ≫ h) hfgh := by
  apply cokernel_hom_ext f
  simp only [← Category.assoc, toCokernel_cokernelDesc]

/-- A morphism out of a filtered cokernel is determined by its composite with the projection. -/
theorem cokernelDesc_unique (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (k : cokernel f ⟶ Z) (hk : toCokernel f ≫ k = g) :
    k = cokernelDesc f g hfg := by
  apply cokernel_hom_ext f
  rw [hk, toCokernel_cokernelDesc]

/-- The filtered cokernel projection exhibits the quotient-filtered cokernel as a categorical
cokernel. -/
noncomputable def toCokernelIsColimit (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (toCokernel f) (comp_toCokernel f)) :=
  Cofork.IsColimit.mk _
    (fun cofork => cokernelDesc f (Cofork.π cofork) (CokernelCofork.condition cofork))
    (fun cofork => toCokernel_cokernelDesc f (Cofork.π cofork)
      (CokernelCofork.condition cofork))
    (fun cofork morphism condition => cokernelDesc_unique f (Cofork.π cofork)
      (CokernelCofork.condition cofork) morphism condition)

/-- The chosen universal cokernel descent computes to `cokernelDesc`. -/
@[simp]
theorem toCokernelIsColimit_desc (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    (toCokernelIsColimit f).desc (CokernelCofork.ofπ g hfg) =
      cokernelDesc f g hfg := rfl

/-- The filtered cokernel projection is epic. -/
instance toCokernel_epi (f : X ⟶ Y) : Epi (toCokernel f) := by
  constructor
  intro Z g h w
  exact cokernel_hom_ext f w

end Cokernel

section Kernel

variable [HasZeroMorphisms C] [HasKernels C]

/-- A morphism annihilating `f` factors through the ambient kernel subobject. -/
theorem kernelLift_factors (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    (kernelSubobject f.hom).Factors g.hom :=
  kernelSubobject_factors f.hom g.hom (hom_comp_eq_zero g f hgf)

section

variable [HasPullbacks C]

/-- The ambient morphism underlying the lift into a filtered kernel. -/
noncomputable abbrev kernelLiftHom (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    Z.obj ⟶ (kernel f).obj :=
  (kernelSubobject f.hom).factorThru g.hom (kernelLift_factors f g hgf)

/-- The ambient kernel lift preserves the induced filtration. -/
theorem kernelLift_preserves (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0)
    (p : ℤ) :
    ((kernel f).filtration p).Factors
      ((Z.filtration p).arrow ≫ kernelLiftHom f g hgf) := by
  apply (Limits.pullback_factors_iff (kernelSubobject f.hom).arrow
    (X.filtration p) _).2
  change (X.filtration p).Factors
    (((Z.filtration p).arrow ≫
      (kernelSubobject f.hom).factorThru g.hom (kernelLift_factors f g hgf)) ≫
        (kernelSubobject f.hom).arrow)
  rw [Category.assoc, Subobject.factorThru_arrow]
  exact g.preserves p

/-- The canonical filtered lift of a morphism annihilated by `f`. -/
noncomputable def kernelLift (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    Z ⟶ kernel f where
  hom := kernelLiftHom f g hgf
  preserves := kernelLift_preserves f g hgf

/-- The underlying map of the filtered kernel lift is the ambient kernel-subobject lift. -/
@[simp]
theorem kernelLift_hom (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    (kernelLift f g hgf).hom = kernelLiftHom f g hgf := rfl

/-- Composing the canonical filtered kernel lift with the kernel inclusion recovers the original
morphism. -/
@[reassoc (attr := simp)]
theorem kernelLift_kernelι (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    kernelLift f g hgf ≫ kernelι f = g := by
  apply Hom.ext
  change (kernelSubobject f.hom).factorThru g.hom (kernelLift_factors f g hgf) ≫
    (kernelSubobject f.hom).arrow = g.hom
  exact Subobject.factorThru_arrow _ _ _

/-- Precomposing a filtered kernel lift agrees with the lift of the precomposite. -/
theorem comp_kernelLift {W : DecreasingFilteredObject C}
    (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) (h : W ⟶ Z)
    (hhgf : (h ≫ g) ≫ f = 0) :
    h ≫ kernelLift f g hgf = kernelLift f (h ≫ g) hhgf := by
  apply Hom.ext
  apply (cancel_mono (kernelSubobject f.hom).arrow).1
  change (h.hom ≫ (kernelSubobject f.hom).factorThru g.hom
    (kernelLift_factors f g hgf)) ≫ (kernelSubobject f.hom).arrow =
      (kernelSubobject f.hom).factorThru (h.hom ≫ g.hom)
        (kernelLift_factors f (h ≫ g) hhgf) ≫ (kernelSubobject f.hom).arrow
  simp only [Category.assoc, Subobject.factorThru_arrow]

/-- A morphism into a filtered kernel is determined by its composite with the inclusion. -/
theorem kernelLift_unique (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0)
    (k : Z ⟶ kernel f) (hk : k ≫ kernelι f = g) :
    k = kernelLift f g hgf := by
  apply Hom.ext
  apply (cancel_mono (kernelSubobject f.hom).arrow).1
  change k.hom ≫ (kernelSubobject f.hom).arrow =
    (kernelSubobject f.hom).factorThru g.hom (kernelLift_factors f g hgf) ≫
      (kernelSubobject f.hom).arrow
  rw [Subobject.factorThru_arrow]
  exact congrArg (fun k : Z ⟶ X => k.hom) hk

/-- Two morphisms into a filtered kernel agree when they agree after the inclusion. -/
theorem kernel_hom_ext (f : X ⟶ Y) {g h : Z ⟶ kernel f}
    (w : g ≫ kernelι f = h ≫ kernelι f) : g = h := by
  apply Hom.ext
  apply (cancel_mono (kernelSubobject f.hom).arrow).1
  exact congrArg (fun k : Z ⟶ X => k.hom) w

/-- The filtered kernel inclusion exhibits the induced filtered kernel as a categorical kernel. -/
noncomputable def kernelιIsLimit (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  Fork.IsLimit.mk _
    (fun fork => kernelLift f (Fork.ι fork) (KernelFork.condition fork))
    (fun fork => kernelLift_kernelι f (Fork.ι fork) (KernelFork.condition fork))
    (fun fork morphism condition => kernelLift_unique f (Fork.ι fork)
      (KernelFork.condition fork) morphism condition)

/-- The chosen universal kernel lift computes to `kernelLift`. -/
@[simp]
theorem kernelιIsLimit_lift (f : X ⟶ Y) (g : Z ⟶ X) (hgf : g ≫ f = 0) :
    (kernelιIsLimit f).lift (KernelFork.ofι g hgf) = kernelLift f g hgf := rfl

/-- The filtered kernel inclusion is monic. -/
instance kernelι_mono (f : X ⟶ Y) : Mono (kernelι f) := by
  constructor
  intro Z g h w
  exact kernel_hom_ext f w

end

end Kernel

end CategoryTheory.DecreasingFilteredObject.Hom
