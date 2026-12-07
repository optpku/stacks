module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase.Identity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Evaluation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Symmetry.Swap
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-! # Kernel-pair groupoids in algebraic spaces -/

@[expose] public section

-- Public constructions retain their private coordinate data in their explicit bodies.
set_option backward.privateInPublic true
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Bicategory
open FiberedCategoryOver.Groupoids BasedNatIso
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X U : GroupoidsOver S} (f : U ⟶ X)

/-- The source map of the kernel-pair groupoid, as a morphism of algebraic spaces. -/
def groupoidSource {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    FR ⟶ FU :=
  toGroupoids.recover eR eU (KernelPair.pr1.{u + 1, u, u + 1} f)

/-- The target map of the kernel-pair groupoid, as a morphism of algebraic spaces. -/
def groupoidTarget {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    FR ⟶ FU :=
  toGroupoids.recover eR eU (KernelPair.pr0.{u + 1, u, u + 1} f)

/-- The identity-arrow map of the kernel-pair groupoid, as a morphism of algebraic spaces. -/
def groupoidIdentity {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    FU ⟶ FR :=
  toGroupoids.recover eU eR (FiberedCategoryOver.Groupoids.Hom.diagonal f)

/-- The inverse-arrow map of the kernel-pair groupoid, as a morphism of algebraic spaces. -/
def groupoidInverse {FR : AlgebraicSpace S}
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    FR ⟶ FR :=
  toGroupoids.recover eR eR (TwoFibreProduct.swap.{u + 1, u, u + 1, u} f f)

/-- Compatibility with presented algebraic-space maps is closed under composition. -/
private theorem inducesHom_comp {F G H : AlgebraicSpace S}
    {A B C : GroupoidsOver S} (eA : A ≌ F.toGroupoids)
    (eB : B ≌ G.toGroupoids) (eC : C ≌ H.toGroupoids)
    {φ : A ⟶ B} {ψ : B ⟶ C} {a : F ⟶ G} {b : G ⟶ H}
    (hφ : toGroupoids.InducesHom φ eA eB a)
    (hψ : toGroupoids.InducesHom ψ eB eC b) :
    toGroupoids.InducesHom (φ ≫ ψ) eA eC (a ≫ b) := by
  rcases hφ with ⟨i⟩
  rcases hψ with ⟨j⟩
  exact ⟨α_ φ ψ eC.hom ≪≫ whiskerLeftIso φ j ≪≫
    (α_ φ eB.hom (toGroupoids.map b)).symm ≪≫
    whiskerRightIso i (toGroupoids.map b) ≪≫
    α_ eA.hom (toGroupoids.map a) (toGroupoids.map b)⟩

/-- The first projection of the algebraic-space pullback, transported to groupoid fibrations,
induces the composite of `pullback.fst` with the source map. -/
private theorem pullbackCone_fst_induces {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.InducesHom
      (toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        KernelPair.pr1.{u + 1, u, u + 1} f)
      (Bicategory.Equivalence.id _) eU
      (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidSource f eU eR) :=
  by
    exact inducesHom_comp (Bicategory.Equivalence.id _) eR eU
      (toGroupoids.ofHom.induces _ _ _)
      (toGroupoids.InducesHom.recover eR eU (KernelPair.pr1 f))

/-- The second projection of the algebraic-space pullback, transported to groupoid fibrations,
induces the same algebraic-space map as `pullbackCone_fst_induces`. -/
private theorem pullbackCone_snd_induces {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.InducesHom
      (toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        KernelPair.pr0.{u + 1, u, u + 1} f)
      (Bicategory.Equivalence.id _) eU
      (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidSource f eU eR) :=
  by
    rw [pullback.condition]
    exact inducesHom_comp (Bicategory.Equivalence.id _) eR eU
      (toGroupoids.ofHom.induces _ _ _)
      (toGroupoids.InducesHom.recover eR eU (KernelPair.pr0 f))

private theorem pullbackCone_snd_source_induces {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.InducesHom
      (toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        KernelPair.pr1.{u + 1, u, u + 1} f)
      (Bicategory.Equivalence.id _) eU
      (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidSource f eU eR) :=
  inducesHom_comp (Bicategory.Equivalence.id _) eR eU
    (toGroupoids.ofHom.induces _ _ _)
    (toGroupoids.InducesHom.recover eR eU _)

private theorem pullbackCone_fst_target_induces {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.InducesHom
      (toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        KernelPair.pr0.{u + 1, u, u + 1} f)
      (Bicategory.Equivalence.id _) eU
      (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidTarget f eU eR) :=
  inducesHom_comp (Bicategory.Equivalence.id _) eR eU
    (toGroupoids.ofHom.induces _ _ _)
    (toGroupoids.InducesHom.recover eR eU _)

/-- Whiskering the two algebraic-space pullback projections by source and target yields equal
morphisms of presented groupoid fibrations. -/
private theorem pullbackMap_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.map (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        toGroupoids.map (groupoidSource f eU eR) =
      toGroupoids.map (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        toGroupoids.map (groupoidTarget f eU eR) :=
  by
    rw [← toGroupoids.map_comp, ← toGroupoids.map_comp, pullback.condition]

/-- Whiskering the two algebraic-space pullback projections by source and target yields
2-isomorphic morphisms of presented groupoid fibrations. -/
private def pullbackMapIso {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.map (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        toGroupoids.map (groupoidSource f eU eR) ≅
      toGroupoids.map (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
        toGroupoids.map (groupoidTarget f eU eR) :=
  eqToIso (pullbackMap_eq f eU eR)

private theorem groupoidInverse_source_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidInverse f eR ≫ groupoidSource f eU eR = groupoidTarget f eU eR := by
  have h₁ : toGroupoids.InducesHom
      (TwoFibreProduct.swap.{u + 1, u, u + 1, u} f f ≫ KernelPair.pr1 f)
      eR eU (groupoidInverse f eR ≫ groupoidSource f eU eR) :=
    inducesHom_comp eR eR eU
      (toGroupoids.InducesHom.recover eR eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  have h₂ : toGroupoids.InducesHom
      (TwoFibreProduct.swap.{u + 1, u, u + 1, u} f f ≫ KernelPair.pr1 f)
      eR eU (groupoidTarget f eU eR) := by
    rw [TwoFibreProduct.swap.snd]
    exact toGroupoids.InducesHom.recover eR eU _
  exact ((toGroupoids.InducesHom.iff_recover_eq eR eU _ _).mp h₁).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq eR eU _ _).mp h₂)

private theorem groupoidInverse_target_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidInverse f eR ≫ groupoidTarget f eU eR = groupoidSource f eU eR := by
  have h₁ : toGroupoids.InducesHom
      (TwoFibreProduct.swap.{u + 1, u, u + 1, u} f f ≫ KernelPair.pr0 f)
      eR eU (groupoidInverse f eR ≫ groupoidTarget f eU eR) :=
    inducesHom_comp eR eR eU
      (toGroupoids.InducesHom.recover eR eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  have h₂ : toGroupoids.InducesHom
      (TwoFibreProduct.swap.{u + 1, u, u + 1, u} f f ≫ KernelPair.pr0 f)
      eR eU (groupoidSource f eU eR) := by
    rw [TwoFibreProduct.swap.fst]
    exact toGroupoids.InducesHom.recover eR eU _
  exact ((toGroupoids.InducesHom.iff_recover_eq eR eU _ _).mp h₁).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq eR eU _ _).mp h₂)

private def ofHom_id_iso {F : AlgebraicSpace S} {A : GroupoidsOver S}
    (e : A ≌ F.toGroupoids) :
    toGroupoids.ofHom e e (𝟙 F) ≅ 𝟙 A := by
  change ((e.hom ≫ toGroupoids.map (𝟙 F)) ≫ e.inv) ≅ 𝟙 A
  rw [toGroupoids.map_id]
  exact α_ e.hom (𝟙 _) e.inv ≪≫
    whiskerLeftIso e.hom (λ_ e.inv) ≪≫ e.unit.symm

private theorem groupoidIdentity_source_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidIdentity f eU eR ≫ groupoidSource f eU eR = 𝟙 FU := by
  let φ := FiberedCategoryOver.Groupoids.Hom.diagonal f ≫
    KernelPair.pr1.{u + 1, u, u + 1} f
  have hφ : toGroupoids.InducesHom φ eU eU (𝟙 FU) := by
    rcases toGroupoids.ofHom.induces eU eU (𝟙 FU) with ⟨h₀⟩
    refine ⟨?_⟩
    exact whiskerRightIso
      ((FiberedCategoryOver.Groupoids.Hom.diagonal.sndIso f) ≪≫
        (ofHom_id_iso eU).symm) eU.hom ≪≫ h₀
  have hc : toGroupoids.InducesHom φ eU eU
      (groupoidIdentity f eU eR ≫ groupoidSource f eU eR) :=
    inducesHom_comp eU eR eU
      (toGroupoids.InducesHom.recover eU eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  exact ((toGroupoids.InducesHom.iff_recover_eq eU eU _ _).mp hc).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq eU eU _ _).mp hφ)

private theorem groupoidIdentity_target_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidIdentity f eU eR ≫ groupoidTarget f eU eR = 𝟙 FU := by
  let φ := FiberedCategoryOver.Groupoids.Hom.diagonal f ≫
    KernelPair.pr0.{u + 1, u, u + 1} f
  have hφ : toGroupoids.InducesHom φ eU eU (𝟙 FU) := by
    rcases toGroupoids.ofHom.induces eU eU (𝟙 FU) with ⟨h₀⟩
    refine ⟨?_⟩
    exact whiskerRightIso
      ((FiberedCategoryOver.Groupoids.Hom.diagonal.fstIso f) ≪≫
        (ofHom_id_iso eU).symm) eU.hom ≪≫ h₀
  have hc : toGroupoids.InducesHom φ eU eU
      (groupoidIdentity f eU eR ≫ groupoidTarget f eU eR) :=
    inducesHom_comp eU eR eU
      (toGroupoids.InducesHom.recover eU eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  exact ((toGroupoids.InducesHom.iff_recover_eq eU eU _ _).mp hc).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq eU eU _ _).mp hφ)

private theorem inducesHom_of_iso_left {F G : AlgebraicSpace S}
    {A B : GroupoidsOver S} (eA : A ≌ F.toGroupoids) (eB : B ≌ G.toGroupoids)
    {φ ψ : A ⟶ B} {f : F ⟶ G} (h : Nonempty (φ ≅ ψ))
    (hψ : toGroupoids.InducesHom ψ eA eB f) :
    toGroupoids.InducesHom φ eA eB f := by
  rcases h with ⟨i⟩
  rcases hψ with ⟨j⟩
  exact ⟨whiskerRightIso i eB.hom ≪≫ j⟩

/-- The presented first projection composed with `KernelPair.pr1.{u + 1, u, u + 1}` is 2-isomorphic to the ofHom of
`pullback.fst ≫ source`. -/
private def ofHomFst_comp_pr1_iso {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
        (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
      KernelPair.pr1.{u + 1, u, u + 1} f ≅
      toGroupoids.ofHom (Bicategory.Equivalence.id _) eU
        (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
          groupoidSource f eU eR) :=
  α_ ((Bicategory.Equivalence.id _).hom ≫
        toGroupoids.map
          (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)))
      eR.inv (KernelPair.pr1.{u + 1, u, u + 1} f) ≪≫
    whiskerLeftIso
      ((Bicategory.Equivalence.id _).hom ≫
        toGroupoids.map
          (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)))
      ((ρ_ (eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f)).symm ≪≫
        whiskerLeftIso (eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f) eU.unit ≪≫
        α_ (eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f) eU.hom eU.inv) ≪≫
    α_ ((Bicategory.Equivalence.id _).hom ≫
          toGroupoids.map
            (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)))
        ((eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f) ≫ eU.hom) eU.inv ≪≫
    whiskerRightIso
      (α_ (Bicategory.Equivalence.id _).hom
          (toGroupoids.map
            (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)))
          ((eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f) ≫ eU.hom)).symm
      eU.inv ≪≫
    whiskerRightIso
      (whiskerLeftIso (Bicategory.Equivalence.id _).hom
        (whiskerLeftIso
          (toGroupoids.map
            (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)))
          (toGroupoids.evalMapIso ((eR.inv ≫ KernelPair.pr1.{u + 1, u, u + 1} f) ≫ eU.hom))))
      eU.inv

/-- The presented second projection composed with `KernelPair.pr0.{u + 1, u, u + 1}` is 2-isomorphic to the ofHom of
`pullback.snd ≫ target`. -/
private def ofHomSnd_comp_pr0_iso {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
        (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
      KernelPair.pr0.{u + 1, u, u + 1} f ≅
      toGroupoids.ofHom (Bicategory.Equivalence.id _) eU
        (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
          groupoidTarget f eU eR) :=
  α_ ((Bicategory.Equivalence.id _).hom ≫
        toGroupoids.map
          (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)))
      eR.inv (KernelPair.pr0.{u + 1, u, u + 1} f) ≪≫
    whiskerLeftIso
      ((Bicategory.Equivalence.id _).hom ≫
        toGroupoids.map
          (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)))
      ((ρ_ (eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f)).symm ≪≫
        whiskerLeftIso (eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f) eU.unit ≪≫
        α_ (eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f) eU.hom eU.inv) ≪≫
    α_ ((Bicategory.Equivalence.id _).hom ≫
          toGroupoids.map
            (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)))
        ((eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f) ≫ eU.hom) eU.inv ≪≫
    whiskerRightIso
      (α_ (Bicategory.Equivalence.id _).hom
          (toGroupoids.map
            (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)))
          ((eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f) ≫ eU.hom)).symm
      eU.inv ≪≫
    whiskerRightIso
      (whiskerLeftIso (Bicategory.Equivalence.id _).hom
        (whiskerLeftIso
          (toGroupoids.map
            (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)))
          (toGroupoids.evalMapIso ((eR.inv ≫ KernelPair.pr0.{u + 1, u, u + 1} f) ≫ eU.hom))))
      eU.inv

/-- The unique comparison 2-iso between the two pullback projections. -/
private def pullbackProjectionsIso {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
        (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
      KernelPair.pr1.{u + 1, u, u + 1} f ≅
      toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
        (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
      KernelPair.pr0.{u + 1, u, u + 1} f :=
  ofHomFst_comp_pr1_iso f eU eR ≪≫
    whiskerRightIso
      (whiskerLeftIso (Bicategory.Equivalence.id _).hom
        (pullbackMapIso f eU eR))
      eU.inv ≪≫
    (ofHomSnd_comp_pr0_iso f eU eR).symm

/-- The cone on `(pr₁, pr₀)` with apex the groupoid fibration of the algebraic-space
pullback of source and target. -/
private def pullbackCone {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    PseudoPullbackCone (KernelPair.pr1.{u + 1, u, u + 1} f) (KernelPair.pr0.{u + 1, u, u + 1} f) where
  pt := (pullback (groupoidSource f eU eR) (groupoidTarget f eU eR)).toGroupoids
  fst :=
    toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
      (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR))
  snd :=
    toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
      (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR))
  iso := pullbackProjectionsIso f eU eR

/-- The 1-morphism from the algebraic-space pullback of source and target to the kernel
pair, obtained by lifting the two pullback projections. -/
def pullbackToPair {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    (pullback (groupoidSource f eU eR) (groupoidTarget f eU eR)).toGroupoids ⟶
      KernelPair.composablePairs.{u + 1, u, u + 1} f :=
  TwoFibreProduct.lift (pullbackCone f eU eR)

/-- The composition map of the kernel-pair groupoid, as a morphism of algebraic spaces. -/
def groupoidCompose {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    pullback (groupoidSource f eU eR) (groupoidTarget f eU eR) ⟶ FR :=
  toGroupoids.recover (Bicategory.Equivalence.id _) eR
    (pullbackToPair f eU eR ≫ KernelPair.pr02.{u + 1, u, u + 1} f)

private theorem groupoidCompose_source_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidCompose f eU eR ≫ groupoidSource f eU eR =
      pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidSource f eU eR := by
  let φ := (pullbackToPair f eU eR ≫ KernelPair.pr02 f) ≫
    KernelPair.pr1.{u + 1, u, u + 1} f
  have hφ : toGroupoids.InducesHom φ (Bicategory.Equivalence.id _) eU
      (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidSource f eU eR) := by
    apply inducesHom_of_iso_left (Bicategory.Equivalence.id _) eU
      (show Nonempty (φ ≅
        toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.snd (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
          KernelPair.pr1.{u + 1, u, u + 1} f) from ?_)
      (pullbackCone_snd_source_induces f eU eR)
    exact ⟨α_ (pullbackToPair f eU eR) (KernelPair.pr02 f) (KernelPair.pr1 f) ≪≫
      whiskerLeftIso (pullbackToPair f eU eR)
        (TwoFibreProduct.lift.sndIso (KernelPair.pr02Cone f)) ≪≫
      (α_ (pullbackToPair f eU eR)
        (KernelPair.pairPr1 f) (KernelPair.pr1.{u + 1, u, u + 1} f)).symm ≪≫
      whiskerRightIso (TwoFibreProduct.lift.sndIso (pullbackCone f eU eR))
        (KernelPair.pr1.{u + 1, u, u + 1} f)⟩
  have hc : toGroupoids.InducesHom φ (Bicategory.Equivalence.id _) eU
      (groupoidCompose f eU eR ≫ groupoidSource f eU eR) :=
    inducesHom_comp (Bicategory.Equivalence.id _) eR eU
      (toGroupoids.InducesHom.recover (Bicategory.Equivalence.id _) eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  exact ((toGroupoids.InducesHom.iff_recover_eq (Bicategory.Equivalence.id _) eU _ _).mp hc).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq (Bicategory.Equivalence.id _) eU _ _).mp hφ)

private theorem groupoidCompose_target_eq {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids)
    (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    groupoidCompose f eU eR ≫ groupoidTarget f eU eR =
      pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidTarget f eU eR := by
  let φ := (pullbackToPair f eU eR ≫ KernelPair.pr02 f) ≫
    KernelPair.pr0.{u + 1, u, u + 1} f
  have hφ : toGroupoids.InducesHom φ (Bicategory.Equivalence.id _) eU
      (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR) ≫
        groupoidTarget f eU eR) := by
    apply inducesHom_of_iso_left (Bicategory.Equivalence.id _) eU
      (show Nonempty (φ ≅
        toGroupoids.ofHom (Bicategory.Equivalence.id _) eR
          (pullback.fst (groupoidSource f eU eR) (groupoidTarget f eU eR)) ≫
          KernelPair.pr0.{u + 1, u, u + 1} f) from ?_)
      (pullbackCone_fst_target_induces f eU eR)
    exact ⟨α_ (pullbackToPair f eU eR) (KernelPair.pr02 f) (KernelPair.pr0 f) ≪≫
      whiskerLeftIso (pullbackToPair f eU eR)
        (TwoFibreProduct.lift.fstIso (KernelPair.pr02Cone f)) ≪≫
      (α_ (pullbackToPair f eU eR)
        (KernelPair.pairPr0 f) (KernelPair.pr0.{u + 1, u, u + 1} f)).symm ≪≫
      whiskerRightIso (TwoFibreProduct.lift.fstIso (pullbackCone f eU eR))
        (KernelPair.pr0.{u + 1, u, u + 1} f)⟩
  have hc : toGroupoids.InducesHom φ (Bicategory.Equivalence.id _) eU
      (groupoidCompose f eU eR ≫ groupoidTarget f eU eR) :=
    inducesHom_comp (Bicategory.Equivalence.id _) eR eU
      (toGroupoids.InducesHom.recover (Bicategory.Equivalence.id _) eR _)
      (toGroupoids.InducesHom.recover eR eU _)
  exact ((toGroupoids.InducesHom.iff_recover_eq (Bicategory.Equivalence.id _) eU _ _).mp hc).symm.trans
    ((toGroupoids.InducesHom.iff_recover_eq (Bicategory.Equivalence.id _) eU _ _).mp hφ)

/-- The kernel-pair groupoid in algebraic spaces associated to `f`, relative to chosen
presentations of `U` and of the kernel pair. -/
def groupoidWith {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    GroupoidAlgebraicSpace (ofOver (Over.mk (𝟙 S))) where
  U := (extendBaseOver (𝟙 S)).obj FU
  R := (extendBaseOver (𝟙 S)).obj FR
  s := (extendBaseOver (𝟙 S)).map (groupoidSource f eU eR)
  t := (extendBaseOver (𝟙 S)).map (groupoidTarget f eU eR)
  c :=
    (PreservesPullback.iso (extendBaseOver (𝟙 S)) (groupoidSource f eU eR)
          (groupoidTarget f eU eR)).inv ≫
      (extendBaseOver (𝟙 S)).map (groupoidCompose f eU eR)
  e := (extendBaseOver (𝟙 S)).map (groupoidIdentity f eU eR)
  i := (extendBaseOver (𝟙 S)).map (groupoidInverse f eR)
  comp_source := by
    change (PreservesPullback.iso (extendBaseOver (𝟙 S))
      (groupoidSource f eU eR) (groupoidTarget f eU eR)).inv ≫
        ((extendBaseOver (𝟙 S)).map (groupoidCompose f eU eR) ≫
          (extendBaseOver (𝟙 S)).map (groupoidSource f eU eR)) = _
    rw [← (extendBaseOver (𝟙 S)).map_comp, groupoidCompose_source_eq]
    rw [Functor.map_comp]
    exact PreservesPullback.iso_inv_snd_assoc (extendBaseOver (𝟙 S))
      (groupoidSource f eU eR) (groupoidTarget f eU eR) _
  comp_target := by
    change (PreservesPullback.iso (extendBaseOver (𝟙 S))
      (groupoidSource f eU eR) (groupoidTarget f eU eR)).inv ≫
        ((extendBaseOver (𝟙 S)).map (groupoidCompose f eU eR) ≫
          (extendBaseOver (𝟙 S)).map (groupoidTarget f eU eR)) = _
    rw [← (extendBaseOver (𝟙 S)).map_comp, groupoidCompose_target_eq]
    rw [Functor.map_comp]
    exact PreservesPullback.iso_inv_fst_assoc (extendBaseOver (𝟙 S))
      (groupoidSource f eU eR) (groupoidTarget f eU eR) _
  identity_source := by
    change (extendBaseOver (𝟙 S)).map
        (groupoidIdentity f eU eR ≫ groupoidSource f eU eR) =
      (extendBaseOver (𝟙 S)).map (𝟙 FU)
    rw [groupoidIdentity_source_eq]
  identity_target := by
    change (extendBaseOver (𝟙 S)).map
        (groupoidIdentity f eU eR ≫ groupoidTarget f eU eR) =
      (extendBaseOver (𝟙 S)).map (𝟙 FU)
    rw [groupoidIdentity_target_eq]
  inverse_source := by
    change (extendBaseOver (𝟙 S)).map
        (groupoidInverse f eR ≫ groupoidSource f eU eR) =
      (extendBaseOver (𝟙 S)).map (groupoidTarget f eU eR)
    rw [groupoidInverse_source_eq]
  inverse_target := by
    change (extendBaseOver (𝟙 S)).map
        (groupoidInverse f eR ≫ groupoidTarget f eU eR) =
      (extendBaseOver (𝟙 S)).map (groupoidSource f eU eR)
    rw [groupoidInverse_target_eq]
  associativity := sorry
  right_identity := sorry
  left_identity := sorry
  inverse_comp := sorry
  comp_inverse := sorry

/-- The object space of `groupoidWith` is the extension of the chosen presentation of `U`. -/
theorem groupoidWith_U {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    (groupoidWith f eU eR).U = (extendBaseOver (𝟙 S)).obj FU := rfl

/-- The arrow space of `groupoidWith` is the extension of the chosen presentation of `R`. -/
theorem groupoidWith_R {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    (groupoidWith f eU eR).R = (extendBaseOver (𝟙 S)).obj FR := rfl

/-- The kernel-pair groupoid in algebraic spaces over `S` associated to a 1-morphism from a
space-representable algebraic stack. -/
def groupoid [AlgebraicStack X] (hU : IsRepresentableByAlgebraicSpace U) :
    GroupoidAlgebraicSpace (ofOver (Over.mk (𝟙 S))) :=
  groupoidWith f (IsRepresentableByAlgebraicSpace.representingEquiv hU)
    (IsRepresentableByAlgebraicSpace.representingEquiv (kernelPair_isRepresentableByAlgebraicSpace f hU))

/-- The object space of the kernel-pair groupoid presents `U`. -/
theorem groupoid_U_spec [AlgebraicStack X] (hU : IsRepresentableByAlgebraicSpace U) :
    Nonempty (U ≌ ((groupoid f hU).U.left).toGroupoids) :=
  by
    let F := IsRepresentableByAlgebraicSpace.representingSpace hU
    change Nonempty (U ≌ (extendBase (𝟙 S) F).toGroupoids)
    let e := extendBaseIdIso F
    refine ⟨(IsRepresentableByAlgebraicSpace.representingEquiv hU).trans
      (Bicategory.Equivalence.mkOfAdjointifyCounit
        (f := toGroupoids.map e.inv) (g := toGroupoids.map e.hom) ?_ ?_)⟩
    · apply eqToIso
      change toGroupoids.map (𝟙 F) = _
      rw [← toGroupoids.map_comp, e.inv_hom_id]
    · apply eqToIso
      rw [← toGroupoids.map_comp, e.hom_inv_id]
      rfl

/-- The arrow space of the kernel-pair groupoid presents the kernel pair. -/
theorem groupoid_R_spec [AlgebraicStack X] (hU : IsRepresentableByAlgebraicSpace U) :
    Nonempty (KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ ((groupoid f hU).R.left).toGroupoids) :=
  by
    let F := IsRepresentableByAlgebraicSpace.representingSpace (kernelPair_isRepresentableByAlgebraicSpace f hU)
    change Nonempty (KernelPair.kernelPair.{u + 1, u, u + 1} f ≌
      (extendBase (𝟙 S) F).toGroupoids)
    let e := extendBaseIdIso F
    refine ⟨(IsRepresentableByAlgebraicSpace.representingEquiv (kernelPair_isRepresentableByAlgebraicSpace f hU)).trans
      (Bicategory.Equivalence.mkOfAdjointifyCounit
        (f := toGroupoids.map e.inv) (g := toGroupoids.map e.hom) ?_ ?_)⟩
    · apply eqToIso
      change toGroupoids.map (𝟙 F) = _
      rw [← toGroupoids.map_comp, e.inv_hom_id]
    · apply eqToIso
      rw [← toGroupoids.map_comp, e.hom_inv_id]
      rfl

/-- The source map of the kernel-pair groupoid induces `KernelPair.pr1.{u + 1, u, u + 1}`. -/
theorem groupoid_s_induces [AlgebraicStack X] (hU : IsRepresentableByAlgebraicSpace U) :
    toGroupoids.InducesHom (KernelPair.pr1.{u + 1, u, u + 1} f) (IsRepresentableByAlgebraicSpace.representingEquiv
        (kernelPair_isRepresentableByAlgebraicSpace f hU))
      (IsRepresentableByAlgebraicSpace.representingEquiv hU) (groupoidSource f (IsRepresentableByAlgebraicSpace.representingEquiv hU)
        (IsRepresentableByAlgebraicSpace.representingEquiv (kernelPair_isRepresentableByAlgebraicSpace f hU))) :=
  toGroupoids.InducesHom.recover _ _ _

/-- The target map of the kernel-pair groupoid induces `KernelPair.pr0.{u + 1, u, u + 1}`. -/
theorem groupoid_t_induces [AlgebraicStack X] (hU : IsRepresentableByAlgebraicSpace U) :
    toGroupoids.InducesHom (KernelPair.pr0.{u + 1, u, u + 1} f) (IsRepresentableByAlgebraicSpace.representingEquiv
        (kernelPair_isRepresentableByAlgebraicSpace f hU))
      (IsRepresentableByAlgebraicSpace.representingEquiv hU) (groupoidTarget f (IsRepresentableByAlgebraicSpace.representingEquiv hU)
        (IsRepresentableByAlgebraicSpace.representingEquiv (kernelPair_isRepresentableByAlgebraicSpace f hU))) :=
  toGroupoids.InducesHom.recover _ _ _

/-- The composition map of the kernel-pair groupoid is recovered from `KernelPair.pr02.{u + 1, u, u + 1}`
after transporting the algebraic-space pullback to the kernel-pair fibre product. -/
theorem groupoid_c_induces {FU FR : AlgebraicSpace S}
    (eU : U ≌ FU.toGroupoids) (eR : KernelPair.kernelPair.{u + 1, u, u + 1} f ≌ FR.toGroupoids) :
    toGroupoids.InducesHom (pullbackToPair f eU eR ≫ KernelPair.pr02.{u + 1, u, u + 1} f)
      (Bicategory.Equivalence.id _) eR (groupoidCompose f eU eR) :=
  toGroupoids.InducesHom.recover _ _ _


namespace FixedAtlas

set_option backward.isDefEq.respectTransparency false

open Opposite

variable {S : Scheme.{u}} {X : GroupoidsOver S}
    (U : Over S) (p : GroupoidsOver.slice U ⟶ X)

/-- The specified scheme map, on its literal functor of points. -/
def map : (ofOver U).toGroupoids ⟶ X := (ofOverSliceEquiv U).hom ≫ p

/-- The arrow presheaf consists of two actual scheme points and a vertical
isomorphism `p(a) ≅ p(b)`. Source is `b`, target is `a`. -/
abbrev arrows : (Over S)ᵒᵖ ⥤ Type u :=
  PresheafKernelPair.presheaf (yoneda.obj U) (map U p)

/-- The fixed atlas, as an fppf sheaf. -/
def objects : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨yoneda.obj U, (ofOver U).isSheaf⟩

/-- Descent of the actual arrow carrier, obtained from the already constructed
kernel-pair space, without choosing a representing object or equivalence. -/
theorem arrows_isSheaf [AlgebraicStack X] :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (arrows U p) :=
  (kernelPairSpace (ofOver U) (map U p)).isSheaf

/-- The arrow sheaf of the specified atlas. Its underlying presheaf is literal. -/
def arrowSheaf [AlgebraicStack X] : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨arrows U p, arrows_isSheaf U p⟩

/-- The arrow sheaf presents the kernel pair of the *specified* slice atlas.
The only source comparison is the canonical scheme/presheaf equivalence;
the point-presheaf comparison retains its explicit forward and reverse functors. -/
def kernelPairEquiv [AlgebraicStack X] :
    KernelPair.kernelPair.{u + 1, u, u + 1} p ≌
      FiberedCategoryOver.Groupoids.ofPresheaf (arrowSheaf U p).obj :=
  (kernelPairSourceEquiv (ofOver U) p (ofOverSliceEquiv U).symm).trans
    (PresheafKernelPair.equivalence (yoneda.obj U) (map U p))

/-- Source reads the second stored point. -/
def source [AlgebraicStack X] : arrowSheaf U p ⟶ objects U :=
  ⟨PresheafKernelPair.snd (yoneda.obj U) (map U p)⟩

/-- Target reads the first stored point. -/
def target [AlgebraicStack X] : arrowSheaf U p ⟶ objects U :=
  ⟨PresheafKernelPair.fst (yoneda.obj U) (map U p)⟩

/-- Identity stores the same point twice and its identity vertical iso. -/
def identity [AlgebraicStack X] : objects U ⟶ arrowSheaf U p :=
  ⟨PresheafKernelPair.diagonal (yoneda.obj U) (map U p)⟩

/-- Inverse swaps the points and reverses their supplied iso. -/
def inverse [AlgebraicStack X] : arrowSheaf U p ⟶ arrowSheaf U p :=
  ⟨{ app := fun _ ↦ TypeCat.ofHom (fun a ↦ ⟨a.snd, a.fst, a.iso.symm⟩)
     naturality := by intros; rfl }⟩

/-- Compose an earlier arrow `a` with a later arrow `b`. Equality transport
only identifies the displayed middle scheme point. -/
def composePoint {T : Over S} (a b : (arrows U p).obj (op T))
    (h : a.fst = b.snd) : (arrows U p).obj (op T) where
  fst := b.fst
  snd := a.snd
  iso := b.iso ≪≫ eqToIso (congrArg (PresheafKernelPair.image (yoneda.obj U)
    (map U p) T) h.symm) ≪≫ a.iso

/-- Restriction respects the explicit vertical-iso composition formula. -/
theorem composePoint_restrict {T T' : Over S} (k : T' ⟶ T)
    (a b : (arrows U p).obj (op T)) (h : a.fst = b.snd) :
    (arrows U p).map k.op (composePoint U p a b h) =
      composePoint U p ((arrows U p).map k.op a) ((arrows U p).map k.op b)
        (congrArg (fun x ↦ (yoneda.obj U).map k.op x) h) := by
  rcases a with ⟨x, y, α⟩
  rcases b with ⟨z, x', β⟩
  dsimp at h
  cases h
  refine PresheafKernelPair.Point.ext (yoneda.obj U) (map U p) _ _ ?_ ?_ ?_
  · rfl
  · rfl
  · dsimp [composePoint, arrows, PresheafKernelPair.presheaf,
      PresheafKernelPair.restrict, PresheafKernelPair.restrictionIso]
    simpa using (PresheafKernelPair.restrictionHom_comp (yoneda.obj U)
      (map U p) k z x y β.hom α.hom).symm

/-- Compose two sheaf maps with the specified matching middle coordinate. -/
def composeMaps [AlgebraicStack X]
    {D : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (a b : D ⟶ arrowSheaf U p) (h : a ≫ target U p = b ≫ source U p) :
    D ⟶ arrowSheaf U p :=
  ⟨{ app := fun T ↦ TypeCat.ofHom (fun x ↦ composePoint U p
        (a.hom.app T x) (b.hom.app T x)
        (congrArg (fun f : D ⟶ objects U ↦ f.hom.app T x) h))
     naturality := by
       intro T T' k
       ext x
       change composePoint U p (a.hom.app T' (D.obj.map k x))
         (b.hom.app T' (D.obj.map k x))
         (congrArg (fun f : D ⟶ objects U ↦ f.hom.app T' (D.obj.map k x)) h) =
           (arrows U p).map k
             (composePoint U p (a.hom.app T x) (b.hom.app T x)
               (congrArg (fun f : D ⟶ objects U ↦ f.hom.app T x) h))
       simpa only [arrowSheaf, Quiver.Hom.op_unop, NatTrans.naturality_apply] using
         (composePoint_restrict U p k.unop (a.hom.app T x)
           (b.hom.app T x) (congrArg (fun f : D ⟶ objects U ↦ f.hom.app T x) h)).symm }⟩

/-- The groupoid is over the terminal sheaf of the fixed big site. -/
abbrev base : Sheaf (Scheme.fppfTopology.over S) (Type u) := ⊤_ _

/-- The fixed scheme atlas over the terminal base sheaf. -/
def objectOver : Over (base (S := S)) := Over.mk (terminal.from (objects U))

/-- The literal arrow sheaf over the terminal base sheaf. -/
def arrowOver [AlgebraicStack X] : Over (base (S := S)) :=
  Over.mk (terminal.from (arrowSheaf U p))

/-- Source as a map over the terminal sheaf. -/
def sourceOver [AlgebraicStack X] : arrowOver U p ⟶ objectOver U :=
  Over.homMk (source U p)

/-- Target as a map over the terminal sheaf. -/
def targetOver [AlgebraicStack X] : arrowOver U p ⟶ objectOver U :=
  Over.homMk (target U p)

/-- Identity as a map over the terminal sheaf. -/
def identityOver [AlgebraicStack X] : objectOver U ⟶ arrowOver U p :=
  Over.homMk (identity U p)

/-- Inverse as a map over the terminal sheaf. -/
def inverseOver [AlgebraicStack X] : arrowOver U p ⟶ arrowOver U p :=
  Over.homMk (inverse U p)

/-- Composition evaluates the two actual pullback projections. -/
def composition [AlgebraicStack X] :
    pullback (targetOver U p) (sourceOver U p) ⟶ arrowOver U p :=
  Over.homMk (composeMaps U p
    (pullback.fst (targetOver U p) (sourceOver U p)).left
    (pullback.snd (targetOver U p) (sourceOver U p)).left
    (congrArg (fun f ↦ f.left) (pullback.condition (f := targetOver U p)
      (g := sourceOver U p))))

/-- The explicit operations obey the internal groupoid laws. -/
theorem laws [AlgebraicStack X] :
    SheafGroupoid.Laws (sourceOver U p) (targetOver U p)
      (identityOver U p) (inverseOver U p) (composition U p) := by
  sorry

/-- The actual kernel-pair sheaf groupoid of a specified scheme map to `X`.
Smoothness and surjectivity of the atlas are needed for the quotient comparison,
not for these operations. No arbitrary presentation equivalence is an input. -/
def groupoid [AlgebraicStack X] :
    SheafGroupoid (Scheme.fppfTopology.over S) (base (S := S)) where
  U := objectOver U
  R := arrowOver U p
  s := sourceOver U p
  t := targetOver U p
  e := identityOver U p
  i := inverseOver U p
  c := composition U p
  laws := laws U p

@[simp] theorem source_app [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (arrows U p).obj T) : (source U p).hom.app T a = a.snd := rfl

@[simp] theorem target_app [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (arrows U p).obj T) : (target U p).hom.app T a = a.fst := rfl

@[simp] theorem identity_app_iso [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (yoneda.obj U).obj T) : ((identity U p).hom.app T a).iso = Iso.refl _ := rfl

@[simp] theorem inverse_app_iso [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (arrows U p).obj T) : ((inverse U p).hom.app T a).iso = a.iso.symm := rfl

@[simp] theorem composePoint_source {T : Over S}
    (a b : (arrows U p).obj (op T)) (h : a.fst = b.snd) :
    (composePoint U p a b h).snd = a.snd := rfl

@[simp] theorem composePoint_target {T : Over S}
    (a b : (arrows U p).obj (op T)) (h : a.fst = b.snd) :
    (composePoint U p a b h).fst = b.fst := rfl

/-- The stored comparison of the composite is the displayed composite of
vertical isomorphisms, in the opposite direction to the groupoid arrows. -/
theorem composePoint_iso {T : Over S}
    (a b : (arrows U p).obj (op T)) (h : a.fst = b.snd) :
    (composePoint U p a b h).iso = b.iso ≪≫
      eqToIso (congrArg (PresheafKernelPair.image (yoneda.obj U) (map U p) T)
        h.symm) ≪≫ a.iso := rfl

@[simp] theorem identity_app_fst [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (yoneda.obj U).obj T) : ((identity U p).hom.app T a).fst = a := rfl

@[simp] theorem identity_app_snd [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (yoneda.obj U).obj T) : ((identity U p).hom.app T a).snd = a := rfl

@[simp] theorem inverse_app_fst [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (arrows U p).obj T) : ((inverse U p).hom.app T a).fst = a.snd := rfl

@[simp] theorem inverse_app_snd [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (a : (arrows U p).obj T) : ((inverse U p).hom.app T a).snd = a.fst := rfl

/-- On any actual composable pair, composition is the explicit point formula. -/
theorem composition_app [AlgebraicStack X] (T : (Over S)ᵒᵖ)
    (x : (pullback (targetOver U p) (sourceOver U p)).left.obj.obj T) :
    (composition U p).left.hom.app T x = composePoint U p
      ((pullback.fst (targetOver U p) (sourceOver U p)).left.hom.app T x)
      ((pullback.snd (targetOver U p) (sourceOver U p)).left.hom.app T x)
      (congrArg (fun f ↦ f.left.hom.app T x)
        (pullback.condition (f := targetOver U p) (g := sourceOver U p))) := rfl

end FixedAtlas

end AlgebraicGeometry.AlgebraicStack
