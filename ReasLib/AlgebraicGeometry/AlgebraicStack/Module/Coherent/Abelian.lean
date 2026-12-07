module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Extensions
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Limits

/-!
# Abelian category of coherent modules on a locally Noetherian algebraic stack

Ambient cokernels of coherent modules are coherent. Images are formed internally
in `Coh`, rather than in all big-fppf modules. Intrinsic kernels are obtained
by quasi-coherent coreflection of the restricted ambient kernel,
and the inclusion into quasi-coherent modules is exact.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable [AlgebraicStack X] [IsLocallyNoetherian X]

/-- The zero sheaf of modules is coherent on a locally Noetherian algebraic stack. -/
instance coherentModuleProperty.containsZero :
    (coherentModuleProperty X).ContainsZero := by
  let R := structureSheaf X
  let M : SheafOfModules.{u} R := ⊤_ _
  have hM : IsZero M := (terminalIsTerminal : IsTerminal M).isZero
  let q : M.QuasicoherentData :=
    { I := X.total
      X := id
      coversTop := fun Y ↦ GrothendieckTopology.covering_of_eq_top _ (by
        rw [Sieve.ext_iff]
        intro Z f
        simp [Sieve.top_apply])
      presentation := fun Y ↦ by
        letI : (SheafOfModules.overFunctor R Y).Additive :=
          { map_add := by intros; rfl }
        have hMY : IsZero (M.over Y) :=
          (SheafOfModules.overFunctor R Y).map_isZero hM
        let g : (M.over Y).GeneratingSections :=
          { I := PEmpty, s := PEmpty.elim, epi := hMY.epi _ }
        have hfree : IsZero (SheafOfModules.free (R := R.over Y) PEmpty.{u + 1}) := by
          apply (IsZero.iff_id_eq_zero _).2
          apply (SheafOfModules.freeHomEquiv _).injective
          funext i
          exact PEmpty.elim i
        exact
          { generators := g
            relations :=
              { I := PEmpty
                s := PEmpty.elim
                epi := (IsZero.of_mono (kernel.ι g.π) hfree).epi _ } } }
  have hq : q.IsFinitePresentation :=
    { isFinite_presentation := fun Y ↦
        { isFiniteType_generators := ⟨inferInstanceAs (Finite PEmpty)⟩
          isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty)⟩ } }
  letI : M.IsFinitePresentation := ⟨⟨q, hq⟩⟩
  exact ⟨⟨M, hM, inferInstance⟩⟩

/-- Coherent modules on a locally Noetherian algebraic stack are closed under
cokernels in the category of all module sheaves. -/
instance coherentModuleProperty.isClosedUnderCokernels :
    (coherentModuleProperty X).IsClosedUnderCokernels :=
  { cokernels_le := by
      rintro _ ⟨f, k, hk, ⟨hX, hY⟩⟩
      letI := hX
      letI := hY
      letI : (cokernel f).IsFinitePresentation :=
        SheafOfModules.IsFinitePresentation.cokernel f
      let e : cokernel f ≅ k.pt :=
        (cokernelIsCokernel f).coconePointUniqueUpToIso hk
      exact
        { toIsFinitePresentation :=
            SheafOfModules.IsFinitePresentation.of_iso (M := cokernel f) (N := k.pt) e } }

/-- The ambient cokernel of a morphism between coherent modules is coherent. -/
instance isCoherent_cokernel {F G : SheafOfModules.{u} (structureSheaf X)}
    [AlgebraicStack.IsCoherent F] [AlgebraicStack.IsCoherent G] (φ : F ⟶ G) :
    AlgebraicStack.IsCoherent (cokernel φ) :=
  (coherentModuleProperty X).prop_cokernel φ inferInstance inferInstance

/-- The intrinsic quasi-coherent kernel of a morphism between coherent modules
has coherent underlying module sheaf. -/
instance isCoherent_toQCoh_kernel {F G : Coh X} (φ : F ⟶ G) :
    AlgebraicStack.IsCoherent
      ((QCoh.inclusion X).obj (kernel (Coh.toQCoh.map φ))) :=
  sorry

namespace Coh

/-- Coherent modules on a locally Noetherian algebraic stack have finite products. -/
instance hasFiniteProducts : HasFiniteProducts (Coh X) :=
  by
    letI : (coherentModuleProperty X).IsClosedUnderExtensions :=
      AlgebraicGeometry.AlgebraicStack.closedUnderExtensions (X := X)
    letI : (coherentModuleProperty X).IsClosedUnderIsomorphisms :=
      ObjectProperty.IsClosedUnderExtensions.closedUnderIsomorphisms _
    letI : (coherentModuleProperty X).IsClosedUnderBinaryProducts := by
      apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
      intro Z hZ
      rcases hZ with ⟨F, hF⟩
      let A := F.obj ⟨WalkingPair.left⟩
      let B := F.obj ⟨WalkingPair.right⟩
      have hA : coherentModuleProperty X A := hF ⟨WalkingPair.left⟩
      have hB : coherentModuleProperty X B := hF ⟨WalkingPair.right⟩
      have hAB : coherentModuleProperty X (A ⊞ B) :=
        (coherentModuleProperty X).prop_biprod hA hB
      let α : F ≅ pair A B := diagramIsoPair F
      have hlim : IsLimit
          ((Cone.postcompose α.symm.hom).obj (BinaryBiproduct.bicone A B).toCone) :=
        (IsLimit.postcomposeHomEquiv α.symm _).2 (BinaryBiproduct.isLimit A B)
      let e : limit F ≅ A ⊞ B := (limit.isLimit F).conePointUniqueUpToIso hlim
      exact (coherentModuleProperty X).prop_of_iso e.symm hAB
    letI : (coherentModuleProperty X).IsClosedUnderFiniteProducts :=
      ObjectProperty.IsClosedUnderFiniteProducts.mk'
    infer_instance

/-- Lift the actual quasi-coherent kernel and reflect its universal property. -/
private theorem hasKernel_and_preserves_toQCoh {F G : Coh X} (φ : F ⟶ G) :
    HasKernel φ ∧ PreservesLimit (parallelPair φ 0) (toQCoh : Coh X ⥤ QCoh X) := by
  letI : (toQCoh : Coh X ⥤ QCoh X).Full := by
    unfold toQCoh
    infer_instance
  letI : (toQCoh : Coh X ⥤ QCoh X).Faithful := by
    unfold toQCoh
    infer_instance
  letI : Functor.PreservesZeroMorphisms (toQCoh : Coh X ⥤ QCoh X) :=
    ⟨fun _ _ ↦ rfl⟩
  let K : Coh X := ⟨(QCoh.inclusion X).obj (kernel (toQCoh.map φ)),
    isCoherent_toQCoh_kernel φ⟩
  let ι : K ⟶ F := ObjectProperty.homMk (kernel.ι (toQCoh.map φ)).hom
  have h : ι ≫ φ = 0 := by
    apply (toQCoh : Coh X ⥤ QCoh X).map_injective
    exact kernel.condition (toQCoh.map φ)
  have hi : IsLimit (toQCoh.mapCone (KernelFork.ofι ι h)) := by
    exact (isLimitMapConeForkEquiv' toQCoh h).symm (kernelIsKernel (toQCoh.map φ))
  have hc := isLimitOfReflects toQCoh hi
  exact ⟨⟨⟨_, hc⟩⟩, preservesLimit_of_preserves_limit_cone hc hi⟩

/-- Ambient cokernels are also the quasi-coherent cokernels. -/
private theorem preservesCokernel_toQCoh {F G : Coh X} (φ : F ⟶ G) :
    PreservesColimit (parallelPair φ 0) (toQCoh : Coh X ⥤ QCoh X) := by
  letI : PreservesColimit (parallelPair φ 0) (inclusion X) :=
    (coherentModuleProperty X).preservesCokernels_ι φ
  letI : PreservesColimit (parallelPair φ 0) (toQCoh ⋙ QCoh.inclusion X) :=
    inferInstanceAs (PreservesColimit (parallelPair φ 0) (inclusion X))
  exact preservesColimit_of_reflects_of_preserves toQCoh (QCoh.inclusion X)

/-- Coherent modules on a locally Noetherian algebraic stack have intrinsic kernels. -/
instance hasKernels : HasKernels (Coh X) :=
  ⟨fun φ ↦ (hasKernel_and_preserves_toQCoh φ).1⟩

/-- Every monomorphism of coherent modules on a locally Noetherian algebraic
stack is normal. -/
instance isNormalMonoCategory : IsNormalMonoCategory (Coh X) := by
  letI : (toQCoh : Coh X ⥤ QCoh X).Faithful := by
    unfold toQCoh
    infer_instance
  letI : (toQCoh : Coh X ⥤ QCoh X).Full := by
    unfold toQCoh
    infer_instance
  letI : Functor.PreservesZeroMorphisms (toQCoh : Coh X ⥤ QCoh X) :=
    ⟨fun _ _ ↦ rfl⟩
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesLimit (parallelPair φ 0) toQCoh :=
    fun φ ↦ (hasKernel_and_preserves_toQCoh φ).2
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesColimit (parallelPair φ 0) toQCoh := preservesCokernel_toQCoh
  letI := NormalEpiCategory.preservesMonomorphisms_of_preservesKernels
    (toQCoh : Coh X ⥤ QCoh X)
  refine ⟨fun {F G} φ _ ↦ ⟨?_⟩⟩
  refine
    { Z := cokernel φ
      g := cokernel.π φ
      w := cokernel.condition φ
      isLimit := ?_ }
  apply isLimitOfReflects toQCoh
  refine (isLimitMapConeForkEquiv' toQCoh (cokernel.condition φ)).symm ?_
  exact Abelian.monoIsKernelOfCokernel _
    (isColimitCoforkMapOfIsColimit' toQCoh (cokernel.condition φ) (cokernelIsCokernel φ))

/-- Every epimorphism of coherent modules on a locally Noetherian algebraic
stack is normal. -/
instance isNormalEpiCategory : IsNormalEpiCategory (Coh X) := by
  letI : (toQCoh : Coh X ⥤ QCoh X).Faithful := by
    unfold toQCoh
    infer_instance
  letI : (toQCoh : Coh X ⥤ QCoh X).Full := by
    unfold toQCoh
    infer_instance
  letI : Functor.PreservesZeroMorphisms (toQCoh : Coh X ⥤ QCoh X) :=
    ⟨fun _ _ ↦ rfl⟩
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesLimit (parallelPair φ 0) toQCoh :=
    fun φ ↦ (hasKernel_and_preserves_toQCoh φ).2
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesColimit (parallelPair φ 0) toQCoh := preservesCokernel_toQCoh
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (toQCoh : Coh X ⥤ QCoh X)
  refine ⟨fun {F G} φ _ ↦ ⟨?_⟩⟩
  refine
    { W := kernel φ
      g := kernel.ι φ
      w := kernel.condition φ
      isColimit := ?_ }
  apply isColimitOfReflects toQCoh
  refine (isColimitMapCoconeCoforkEquiv' toQCoh (kernel.condition φ)).symm ?_
  exact Abelian.epiIsCokernelOfKernel _
    (isLimitForkMapOfIsLimit' toQCoh (kernel.condition φ) (kernelIsKernel φ))

/-- Coherent modules on a locally Noetherian algebraic stack form an abelian category. -/
instance abelian : Abelian (Coh X) where
  toPreadditive := inferInstance
  toIsNormalMonoCategory := isNormalMonoCategory
  toIsNormalEpiCategory := isNormalEpiCategory
  has_finite_products := hasFiniteProducts
  has_kernels := hasKernels
  has_cokernels := inferInstance

/-- The inclusion of coherent modules into all module sheaves preserves finite colimits. -/
instance inclusion_preservesFiniteColimits :
    PreservesFiniteColimits (inclusion X) := by
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesColimit (parallelPair φ 0) (inclusion X) :=
    fun φ ↦ (coherentModuleProperty X).preservesCokernels_ι φ
  exact Functor.preservesFiniteColimits_of_preservesCokernels (inclusion X)

/-- The inclusion of coherent modules into quasi-coherent modules preserves zero morphisms. -/
instance toQCoh_preservesZeroMorphisms :
    Functor.PreservesZeroMorphisms (toQCoh : Coh X ⥤ QCoh X) where
  map_zero _ _ := rfl

/-- The inclusion of coherent modules into quasi-coherent modules preserves finite limits. -/
instance toQCoh_preservesFiniteLimits :
    PreservesFiniteLimits (toQCoh : Coh X ⥤ QCoh X) := by
  letI : ∀ {F G : Coh X} (φ : F ⟶ G),
      PreservesLimit (parallelPair φ 0) toQCoh :=
    fun φ ↦ (hasKernel_and_preserves_toQCoh φ).2
  exact Functor.preservesFiniteLimits_of_preservesKernels toQCoh

/-- The inclusion of coherent modules into quasi-coherent modules preserves finite colimits. -/
instance toQCoh_preservesFiniteColimits :
    PreservesFiniteColimits (toQCoh : Coh X ⥤ QCoh X) := by
  letI : PreservesFiniteColimits (toQCoh ⋙ QCoh.inclusion X) :=
    inclusion_preservesFiniteColimits
  exact preservesFiniteColimits_of_reflects_of_preserves toQCoh (QCoh.inclusion X)

/-- The included coherent kernel is canonically the quasi-coherent coreflection
of the kernel in locally quasi-coherent étale modules with flat base change. -/
def kernelIso_toQCoh {F G : Coh X} (φ : F ⟶ G) :
    toQCoh.obj (kernel φ) ≅
      (LQCohFbc.toQCoh X).obj
        (kernel ((QCoh.toLQCohFbc X).map (toQCoh.map φ))) :=
  PreservesKernel.iso toQCoh φ ≪≫ QCoh.kernelIso_toQCoh (toQCoh.map φ)

/-- The included coherent kernel is canonically the quasi-coherent coreflection
of the étale restriction of the ambient fppf kernel. -/
def kernelIso_toQCoh_fppf {F G : Coh X} (φ : F ⟶ G) :
    toQCoh.obj (kernel φ) ≅
      (LQCohFbc.toQCoh X).obj (QCoh.kernelLQCohFbc (toQCoh.map φ)) :=
  PreservesKernel.iso toQCoh φ ≪≫ QCoh.kernelIso_toQCoh_fppf (toQCoh.map φ)

/-- The inclusion of coherent modules into quasi-coherent modules is exact. -/
theorem toQCoh_exact : exactFunctor (Coh X) (QCoh X) toQCoh :=
  ⟨toQCoh_preservesFiniteLimits, toQCoh_preservesFiniteColimits⟩

end Coh

/-- The image formed internally in `Coh X` has coherent underlying module sheaf.
The ambient big-fppf image need not be coherent. -/
instance isCoherent_image {F G : Coh X} (φ : F ⟶ G) :
    AlgebraicStack.IsCoherent ((Coh.inclusion X).obj (Abelian.image φ)) :=
  (Abelian.image φ).property

/-- The quasi-coherent coreflection of the étale restriction of the ambient
fppf kernel of a morphism between coherent modules has coherent underlying sheaf. -/
instance isCoherent_toQCoh_fppf_kernel {F G : Coh X} (φ : F ⟶ G) :
    AlgebraicStack.IsCoherent
      ((QCoh.inclusion X).obj
        ((LQCohFbc.toQCoh X).obj (QCoh.kernelLQCohFbc (Coh.toQCoh.map φ)))) := by
  let e := (QCoh.inclusion X).mapIso (QCoh.kernelIso_toQCoh_fppf (Coh.toQCoh.map φ))
  obtain ⟨⟨q, hq⟩⟩ := (isCoherent_toQCoh_kernel φ).toIsFinitePresentation
  letI := hq
  let q' : ((QCoh.inclusion X).obj
      ((LQCohFbc.toQCoh X).obj (QCoh.kernelLQCohFbc (Coh.toQCoh.map φ)))).QuasicoherentData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      presentation := fun i ↦ by
        let p := q.presentation i
        let f := e.hom.over (q.X i)
        exact
          { generators := p.generators.ofEpi f
            relations := p.relations.ofEpi
              ((kernelCompMono p.generators.π f).symm ≪≫
                kernelIsoOfEq (SheafOfModules.GeneratingSections.ofEpi_π
                  p.generators f).symm).hom } }
  have hq' : q'.IsFinitePresentation :=
    { isFinite_presentation := fun i ↦
        { isFiniteType_generators :=
            ⟨(hq.isFinite_presentation i).isFiniteType_generators.finite⟩
          isFiniteType_relations :=
            ⟨(hq.isFinite_presentation i).isFiniteType_relations.finite⟩ } }
  exact { toIsFinitePresentation := ⟨⟨q', hq'⟩⟩ }

end AlgebraicGeometry.AlgebraicStack
