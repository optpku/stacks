module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Monoidal module sheaves

This leaf exposes the monoidal structure on sheaves of modules induced by a
monoidal sheafification localization.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

/-- Forgetting fixed coefficients preserves the sheaf condition without a
large-limit hypothesis: the underlying set functor is represented by the
regular module. This also applies when the site is larger than the modules. -/
theorem moduleForget_hasSheafCompose {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (Λ : Type w) [CommRing Λ] :
    J.HasSheafCompose (forget (ModuleCat.{w} Λ)) := by
  let e : coyoneda.obj (Opposite.op (ModuleCat.of Λ Λ)) ≅ forget (ModuleCat.{w} Λ) :=
    NatIso.ofComponents (fun M ↦ Equiv.toIso
      { toFun := fun (f : ModuleCat.of Λ Λ ⟶ M) ↦ f.hom (1 : Λ)
        invFun := fun (m : M) ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)
        left_inv := by
          intro f
          apply ModuleCat.hom_ext
          apply LinearMap.ext_ring
          simp
        right_inv := by intro m; simp })
      (by intro M N f; ext g; rfl)
  constructor
  intro P hP
  apply (isSheaf_iff_isSheaf_of_type J _).mpr
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft P e)
    (hP (ModuleCat.of Λ Λ))

/-- Tensor distributes over the coproduct via the canonical colimit comparison. -/
def moduleTensorCoproductIso {Λ : Type w} [CommRing Λ] {I : Type w}
    (M : I → ModuleCat.{w} Λ) (N : ModuleCat.{w} Λ) :
    (∐ M) ⊗ N ≅ ∐ fun i ↦ M i ⊗ N := by
  letI : Limits.PreservesColimits (tensorRight N) :=
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  exact Limits.PreservesCoproduct.iso (tensorRight N) M

/-- The forward comparison sends each tensor of a coproduct injection to the
injection of that tensor factor. -/
@[reassoc (attr := simp)]
theorem moduleTensorCoproductIso_ι {Λ : Type w} [CommRing Λ] {I : Type w}
    (M : I → ModuleCat.{w} Λ) (N : ModuleCat.{w} Λ) (i : I) :
    (Limits.Sigma.ι M i ▷ N) ≫ (moduleTensorCoproductIso M N).hom =
      Limits.Sigma.ι (fun i ↦ M i ⊗ N) i := by
  letI : Limits.PreservesColimits (tensorRight N) :=
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  change (tensorRight N).map (Limits.Sigma.ι M i) ≫ _ = _
  have h : (moduleTensorCoproductIso M N).hom =
      inv (Limits.sigmaComparison (tensorRight N) M) := by
    simp only [moduleTensorCoproductIso, ← Limits.PreservesCoproduct.inv_hom,
      IsIso.Iso.inv_inv]
  rw [h]
  apply Limits.map_ι_comp_inv_sigmaComparison

/-- Pure-tensor computation for the coproduct comparison. -/
@[simp]
theorem moduleTensorCoproductIso_tmul {Λ : Type w} [CommRing Λ] {I : Type w}
    (M : I → ModuleCat.{w} Λ) (N : ModuleCat.{w} Λ) (i : I) (m : M i) (n : N) :
    (moduleTensorCoproductIso M N).hom
        ((Limits.Sigma.ι M i) m ⊗ₜ[Λ] n) =
      Limits.Sigma.ι (fun i ↦ M i ⊗ N) i (m ⊗ₜ[Λ] n) := by
  exact congrArg (fun h ↦ h (m ⊗ₜ[Λ] n)) (moduleTensorCoproductIso_ι M N i)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal]

/-- The monoidal structure on sheaves of `Λ`-modules induced from the site-level monoidal
localization data. -/
instance moduleSheafMonoidalCategory :
    MonoidalCategory (Sheaf J (ModuleCat.{w} Λ)) :=
  Sheaf.monoidalCategory J (ModuleCat.{w} Λ)

variable (Λ)

variable [LocallySmall.{w} C]

/-- Tensor comparison for presheaf stalks, supplied by the monoidal fiber functor. -/
def moduleTensorPresheafStalkIso (p : GrothendieckTopology.Point.{w} J)
    (F G : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    p.presheafFiber.obj (F ⊗ G) ≅ p.presheafFiber.obj F ⊗ p.presheafFiber.obj G := by
  letI : ∀ M : ModuleCat.{w} Λ, Limits.PreservesColimits (tensorRight M) := fun M ↦
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  exact (Functor.Monoidal.μIso p.presheafFiber F G).symm

omit [HasWeakSheafify J (ModuleCat.{w} Λ)] [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal] in
/-- The comparison on a pure tensor represented on a common neighborhood. -/
@[simp]
theorem moduleTensorPresheafStalkIso_germ (p : GrothendieckTopology.Point.{w} J)
    (F G : Cᵒᵖ ⥤ ModuleCat.{w} Λ) (U : C) (x : p.fiber.obj U)
    (s : F.obj (Opposite.op U)) (t : G.obj (Opposite.op U)) :
    (moduleTensorPresheafStalkIso Λ p F G).hom
        (p.toPresheafFiber U x (F ⊗ G) (s ⊗ₜ[Λ] t)) =
      p.toPresheafFiber U x F s ⊗ₜ[Λ] p.toPresheafFiber U x G t := by
  letI : ∀ M : ModuleCat.{w} Λ, Limits.PreservesColimits (tensorRight M) := fun M ↦
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  exact congrArg (fun h ↦ h (s ⊗ₜ[Λ] t)) (p.toPresheafFiber_δ U x F G)

/-- Tensor comparison for sheaf stalks, using the canonical localized fiber functor. -/
def moduleTensorStalkIso (p : GrothendieckTopology.Point.{w} J)
    (F G : Sheaf J (ModuleCat.{w} Λ)) :
    p.sheafFiber.obj (F ⊗ G) ≅ p.sheafFiber.obj F ⊗ p.sheafFiber.obj G := by
  letI : ∀ M : ModuleCat.{w} Λ, Limits.PreservesColimits (tensorRight M) := fun M ↦
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  exact (Functor.Monoidal.μIso p.sheafFiber F G).symm

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparisons commute with the canonical identification of the
stalk of a sheafification with the presheaf stalk. -/
theorem moduleTensorStalkIso_sheafification
    (p : GrothendieckTopology.Point.{w} J) (F G : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    (moduleTensorStalkIso Λ p
        ((presheafToSheaf J (ModuleCat.{w} Λ)).obj F)
        ((presheafToSheaf J (ModuleCat.{w} Λ)).obj G)).inv ≫
      p.sheafFiber.map (Functor.LaxMonoidal.μ
        (presheafToSheaf J (ModuleCat.{w} Λ)) F G) ≫
      (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).hom.app (F ⊗ G) =
    ((p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).hom.app F ⊗ₘ
      (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).hom.app G) ≫
        (moduleTensorPresheafStalkIso Λ p F G).inv := by
  letI : ∀ M : ModuleCat.{w} Λ, Limits.PreservesColimits (tensorRight M) := fun M ↦
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  simpa only [moduleTensorStalkIso, moduleTensorPresheafStalkIso,
    Iso.symm_inv, Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.comp_μ, Category.assoc] using
    (NatTrans.IsMonoidal.tensor (X := F) (Y := G)
      (τ := (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).hom))

set_option backward.isDefEq.respectTransparency false in
/-- The stalk identification of a sheafification cancels its counit. -/
theorem moduleStalkIso_counit (p : GrothendieckTopology.Point.{w} J)
    (F : Sheaf J (ModuleCat.{w} Λ)) :
    (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).inv.app F.1 ≫
      p.sheafFiber.map ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app F) =
        𝟙 (p.sheafFiber.obj F) := by
  change p.presheafFiber.map (toSheafify J F.1) ≫
    p.presheafFiber.map ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app F).hom = _
  rw [← Functor.map_comp, sheafificationAdjunction_counit_app_val,
    toSheafify_sheafifyLift, Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tensor stalks commute with the sheafification counits in the original
section-tensor construction. -/
theorem moduleTensorStalkIso_counit (p : GrothendieckTopology.Point.{w} J)
    (F G : Sheaf J (ModuleCat.{w} Λ)) :
    (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).inv.app (F.1 ⊗ G.1) ≫
      p.sheafFiber.map
        ((Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{w} Λ)) F.1 G.1).inv ≫
          ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app F ⊗ₘ
            (sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app G)) ≫
      (moduleTensorStalkIso Λ p F G).hom =
        (moduleTensorPresheafStalkIso Λ p F.1 G.1).hom := by
  letI : ∀ M : ModuleCat.{w} Λ, Limits.PreservesColimits (tensorRight M) := fun M ↦
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  let e := p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)
  have h := NatTrans.IsMonoidal.tensor (τ := e.inv) F.1 G.1
  simp only [Functor.LaxMonoidal.comp_μ] at h
  apply (cancel_epi (Functor.LaxMonoidal.μ p.presheafFiber F.1 G.1)).1
  simp only [moduleTensorStalkIso, moduleTensorPresheafStalkIso, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.map_μ_δ_assoc]
  erw [← Functor.LaxMonoidal.μ_natural_assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    moduleStalkIso_counit, moduleStalkIso_counit]
  simp
  change (𝟙 (p.sheafFiber.obj F) ⊗ₘ 𝟙 (p.sheafFiber.obj G)) =
    𝟙 (p.sheafFiber.obj F ⊗ p.sheafFiber.obj G)
  simp

/-- The canonical map from pointwise tensor of sections to sections of the sheaf
tensor. -/
def moduleTensorSectionHom
    (F G : Sheaf J (ModuleCat.{w} Λ)) (U : Cᵒᵖ) :
    F.1.obj U ⊗ G.1.obj U ⟶ (F ⊗ G).1.obj U :=
  ((sheafificationAdjunction J (ModuleCat.{w} Λ)).unit.app
        (F.1 ⊗ G.1)).app U ≫
    ((sheafToPresheaf J (ModuleCat.{w} Λ)).map
      ((Functor.Monoidal.μIso
            (presheafToSheaf J (ModuleCat.{w} Λ)) F.1 G.1).inv ≫
        ((sheafificationAdjunction J
              (ModuleCat.{w} Λ)).counit.app F ⊗ₘ
          (sheafificationAdjunction J
              (ModuleCat.{w} Λ)).counit.app G :
            (presheafToSheaf J (ModuleCat.{w} Λ)).obj F.1 ⊗
                (presheafToSheaf J (ModuleCat.{w} Λ)).obj G.1 ⟶
              F ⊗ G))).app U

omit [LocallySmall.{w} C] in
/-- The section tensor is the tensor map of the specified sheafification
adjunction, evaluated on the neighborhood. -/
theorem moduleTensorSectionHom_eq (F G : Sheaf J (ModuleCat.{w} Λ)) (U : Cᵒᵖ) :
    moduleTensorSectionHom Λ F G U =
      (((sheafificationAdjunction J (ModuleCat.{w} Λ)).rightAdjointLaxMonoidal).μ
        F G).app U := rfl

omit [LocallySmall.{w} C] in
set_option backward.isDefEq.respectTransparency false in
/-- The section tensor is natural in both module sheaves. -/
@[reassoc]
theorem moduleTensorSectionHom_naturality
    {F F' G G' : Sheaf J (ModuleCat.{w} Λ)} (f : F ⟶ F') (g : G ⟶ G') (U : Cᵒᵖ) :
    moduleTensorSectionHom Λ F G U ≫ (f ⊗ₘ g).hom.app U =
      (f.hom.app U ⊗ₘ g.hom.app U) ≫ moduleTensorSectionHom Λ F' G' U := by
  letI := (sheafificationAdjunction J (ModuleCat.{w} Λ)).rightAdjointLaxMonoidal
  exact congrArg (fun k ↦ k.app U)
    (Functor.LaxMonoidal.μ_natural
      (F := sheafToPresheaf J (ModuleCat.{w} Λ)) f g).symm

set_option backward.isDefEq.respectTransparency false in
/-- A map from a tensor stalk is determined by pure section tensors on pointed
neighborhoods. The proof uses the actual sheafification counit. -/
theorem moduleTensorStalk_hom_ext (p : GrothendieckTopology.Point.{w} J)
    (F G : Sheaf J (ModuleCat.{w} Λ)) {M : ModuleCat.{w} Λ}
    {f g : p.sheafFiber.obj (F ⊗ G) ⟶ M}
    (h : ∀ (U : C) (x : p.fiber.obj U)
      (s : F.1.obj (Opposite.op U)) (t : G.1.obj (Opposite.op U)),
      f (p.toPresheafFiber U x (F ⊗ G).1
        (moduleTensorSectionHom Λ F G (Opposite.op U) (s ⊗ₜ[Λ] t))) =
      g (p.toPresheafFiber U x (F ⊗ G).1
        (moduleTensorSectionHom Λ F G (Opposite.op U) (s ⊗ₜ[Λ] t)))) :
    f = g := by
  let ψ := (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{w} Λ)) F.1 G.1).inv ≫
    ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app F ⊗ₘ
      (sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app G)
  let a : p.presheafFiber.obj (F.1 ⊗ G.1) ⟶ p.sheafFiber.obj (F ⊗ G) :=
    (p.presheafToSheafCompSheafFiberIso (ModuleCat.{w} Λ)).inv.app (F.1 ⊗ G.1) ≫
    p.sheafFiber.map ψ
  have ha : a = (moduleTensorPresheafStalkIso Λ p F.1 G.1).hom ≫
      (moduleTensorStalkIso Λ p F G).inv := by
    rw [← moduleTensorStalkIso_counit Λ p F G]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  suffices hfg : a ≫ f = a ≫ g by
    have hfg' := congrArg (fun k ↦ (moduleTensorStalkIso Λ p F G).hom ≫
      (moduleTensorPresheafStalkIso Λ p F.1 G.1).inv ≫ k) hfg
    simpa only [ha, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hfg'
  apply p.presheafFiber_hom_ext
  intro U x
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro s t
  have hu := p.toPresheafFiber_naturality_apply (toSheafify J (F.1 ⊗ G.1)) U x
    (s ⊗ₜ[Λ] t)
  have hψ := p.toPresheafFiber_naturality_apply ψ.hom U x
    ((toSheafify J (F.1 ⊗ G.1)).app (Opposite.op U) (s ⊗ₜ[Λ] t))
  change f (p.presheafFiber.map ψ.hom
    (p.presheafFiber.map (toSheafify J (F.1 ⊗ G.1))
      (p.toPresheafFiber U x (F.1 ⊗ G.1) (s ⊗ₜ[Λ] t)))) =
    g (p.presheafFiber.map ψ.hom
    (p.presheafFiber.map (toSheafify J (F.1 ⊗ G.1))
      (p.toPresheafFiber U x (F.1 ⊗ G.1) (s ⊗ₜ[Λ] t))))
  rw [hu, hψ]
  exact h U x s t

set_option backward.isDefEq.respectTransparency false in
/-- On pure section tensors the original section map induces the tensor of
the two section germs under the canonical stalk isomorphism. -/
@[simp]
theorem moduleTensorStalkIso_germ (p : GrothendieckTopology.Point.{w} J)
    (F G : Sheaf J (ModuleCat.{w} Λ)) (U : C) (x : p.fiber.obj U)
    (s : F.1.obj (Opposite.op U)) (t : G.1.obj (Opposite.op U)) :
    (moduleTensorStalkIso Λ p F G).hom
        (p.toPresheafFiber U x (F ⊗ G).1
          (moduleTensorSectionHom Λ F G (Opposite.op U) (s ⊗ₜ[Λ] t))) =
      p.toPresheafFiber U x F.1 s ⊗ₜ[Λ] p.toPresheafFiber U x G.1 t := by
  let ψ := (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{w} Λ)) F.1 G.1).inv ≫
    ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app F ⊗ₘ
      (sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app G)
  have h := p.toPresheafFiber_naturality_apply ψ.hom U x
    ((toSheafify J (F.1 ⊗ G.1)).app (Opposite.op U) (s ⊗ₜ[Λ] t))
  have hu := p.toPresheafFiber_naturality_apply (toSheafify J (F.1 ⊗ G.1)) U x
    (s ⊗ₜ[Λ] t)
  have hc := ConcreteCategory.congr_hom (moduleTensorStalkIso_counit Λ p F G)
    (p.toPresheafFiber U x (F.1 ⊗ G.1) (s ⊗ₜ[Λ] t))
  change (moduleTensorStalkIso Λ p F G).hom
    (p.toPresheafFiber U x (F ⊗ G).1
      (ψ.hom.app (Opposite.op U)
        ((toSheafify J (F.1 ⊗ G.1)).app (Opposite.op U) (s ⊗ₜ[Λ] t)))) = _
  erw [← h, ← hu]
  exact hc.trans (moduleTensorPresheafStalkIso_germ Λ p F.1 G.1 U x s t)

end CategoryTheory.Sheaf
