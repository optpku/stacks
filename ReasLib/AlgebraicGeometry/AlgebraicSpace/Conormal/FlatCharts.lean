module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.ClosedMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Tensor cotangents of the actual ideals on étale charts

The section ideal is taken from the fixed categorical ideal subobject, rather
than supplied as an independent model. The tensor comparison below is the
mathlib map, with the chart ring map installed as the algebra structure.

The affine chart bridge below is stated with explicit generator conditions.
Its existing affine exactness obligation certifies invertibility of a fixed
comparison on ordinary quotients. The chart model is the unique inverse of that
comparison; no existential model is selected as data. The tensor comparison alone does not certify invertibility of
`idealQuotientMap`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.FlatCharts

variable {S : Scheme.{u}}

/-- The actual ideal of sections of the fixed ideal-sheaf subobject on a chart. -/
def sectionIdeal {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X) : Ideal Γ(V.left.left, ⊤) :=
  IdealSheaf.sections (Modules.toCommSubobject (idealSheafSubobject i)) (op V)

def chartIdealSectionsIso {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (idealSheaf i).val.obj U ≅
      ModuleCat.of ((structureSheaf X).obj.obj U)
        (LinearMap.ker ((SheafOfModules.evaluation (structureSheaf X) U).map
          (idealSheafMap i)).hom) :=
  (SheafOfModules.evaluation (structureSheaf X) U).mapIso (idealSheaf_spec i) ≪≫
    PreservesKernel.iso (SheafOfModules.evaluation (structureSheaf X) U) (idealSheafMap i) ≪≫
    ModuleCat.kernelIsoKer
      ((SheafOfModules.evaluation (structureSheaf X) U).map (idealSheafMap i))

set_option backward.isDefEq.respectTransparency false in
/-- Sections of the fixed ideal subobject, identified by its inclusion. -/
def idealSectionIso {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X) :
    (idealSheaf i).val.obj (op V) ≅
      ModuleCat.of Γ(V.left.left, ⊤) (sectionIdeal i V) :=
  (SheafOfModules.evaluation _ (op V)).mapIso
    (Subobject.underlyingIso (Modules.toCommArrow (idealSheafSubobject i))).symm ≪≫
      IdealSheaf.sectionsIso (Modules.toCommSubobject (idealSheafSubobject i)) (op V)
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem idealSectionIso_hom_coe {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X) (s : (idealSheaf i).val.obj (op V)) :
    ((idealSectionIso i V).hom s).val = (idealSheafι i).val.app (op V) s := by
  change (((Subobject.mk (Modules.toCommArrow (idealSheafSubobject i))).arrow).val.app
    (op V)) (((Subobject.underlyingIso (Modules.toCommArrow
      (idealSheafSubobject i))).inv).val.app (op V) s) = _
  exact congrArg (fun f ↦ f.val.app (op V) s)
    (Subobject.underlyingIso_arrow (Modules.toCommArrow (idealSheafSubobject i)))
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem chartIdealSectionsIso_hom_coe {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X) (s : (idealSheaf i).val.obj (op V)) :
    ((chartIdealSectionsIso i (op V)).hom s).val = (idealSheafι i).val.app (op V) s := by
  have h : (chartIdealSectionsIso i (op V)).hom ≫
      ModuleCat.ofHom (LinearMap.ker ((SheafOfModules.evaluation (structureSheaf X)
        (op V)).map (idealSheafMap i)).hom).subtype =
      (SheafOfModules.evaluation (structureSheaf X) (op V)).map (idealSheafι i) := by
    simp [chartIdealSectionsIso, idealSheaf_spec]
    rw [← Functor.map_comp, kernelSubobject_arrow]
  exact congrArg (fun f ↦ f s) h

/-- Restriction carries the actual chart ideal into the chart ideal. -/
theorem sectionIdeal_le_comap {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    {U V : smallEtaleSite X} (k : U ⟶ V) :
    sectionIdeal i V ≤ Ideal.comap k.left.left.appTop.hom (sectionIdeal i U) :=
  IdealSheaf.sections_le_comap (Modules.toCommSubobject (idealSheafSubobject i)) k.op

/-- The ordinary quotient map on the actual ideals under chart restriction. -/
def cotangentRestriction {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    {U V : smallEtaleSite X} (k : U ⟶ V) :
    letI := k.left.left.appTop.hom.toAlgebra
    (sectionIdeal i V).Cotangent →ₗ[Γ(V.left.left, ⊤)] (sectionIdeal i U).Cotangent :=
  letI := k.left.left.appTop.hom.toAlgebra
  Ideal.mapCotangent (sectionIdeal i V) (sectionIdeal i U)
    (Algebra.ofId Γ(V.left.left, ⊤) Γ(U.left.left, ⊤)) (sectionIdeal_le_comap i k)

/-- Restriction of a conormal class is the class of the restricted scalar. -/
@[simp]
theorem cotangentRestriction_toCotangent {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    {U V : smallEtaleSite X} (k : U ⟶ V) :
    letI := k.left.left.appTop.hom.toAlgebra
    ∀ x : sectionIdeal i V,
      cotangentRestriction i k ((sectionIdeal i V).toCotangent x) =
        (sectionIdeal i U).toCotangent
          ⟨k.left.left.appTop x.val, sectionIdeal_le_comap i k x.property⟩ := by
  letI := k.left.left.appTop.hom.toAlgebra
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A small étale chart has the represented étale property required by `Flat.of_etale`. -/
theorem chart_etale {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf U.hom := by
  exact U.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.left)

/-- The ring homomorphism is precisely the global-sections map of the given
scheme edge of the chart square. -/
abbrev ringMap {X X' : AlgebraicSpace S}
    {U : smallEtaleSite X} {V : smallEtaleSite X'} (h : U.left ⟶ V.left) :
    Γ(V.left.left, ⊤) →+* Γ(U.left.left, ⊤) := h.left.appTop.hom

/-- Flatness of the actual affine chart map, with its specified algebra. -/
theorem moduleFlat {X X' : AlgebraicSpace S} (g : X ⟶ X') [Flat g]
    {U : smallEtaleSite X} {V : smallEtaleSite X'}
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    letI := (ringMap h).toAlgebra
    Module.Flat Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) := by
  letI := AlgebraicGeometry.AlgebraicSpace.Flat.of_etale (f := g) U.hom V.hom h
    (chart_etale U) (chart_etale V) w
  exact h.left.flat_appTop

/-- The extended actual section ideal in the tensor presentation of the
base-changed chart ring. -/
def tensorIdeal {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    {U : smallEtaleSite X} (V : smallEtaleSite X') (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    Ideal (Γ(U.left.left, ⊤) ⊗[Γ(V.left.left, ⊤)] Γ(V.left.left, ⊤)) :=
  letI := (ringMap h).toAlgebra
  (sectionIdeal i' V).map Algebra.TensorProduct.includeRight.toRingHom

/-- Collapse the redundant base-ring factor of the tensor chart ring. -/
def tensorRingEquiv {X X' : AlgebraicSpace S}
    {U : smallEtaleSite X} {V : smallEtaleSite X'} (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    Γ(U.left.left, ⊤) ⊗[Γ(V.left.left, ⊤)] Γ(V.left.left, ⊤) ≃ₐ[Γ(U.left.left, ⊤)]
      Γ(U.left.left, ⊤) :=
  letI := (ringMap h).toAlgebra
  Algebra.TensorProduct.rid Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) Γ(U.left.left, ⊤)

/-- The right tensor inclusion becomes the specified chart ring map after collapse. -/
theorem tensorRingEquiv_includeRight {X X' : AlgebraicSpace S}
    {U : smallEtaleSite X} {V : smallEtaleSite X'} (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    (tensorRingEquiv h).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
      ringMap h := by
  letI := (ringMap h).toAlgebra
  ext x
  change x • (1 : Γ(U.left.left, ⊤)) = ringMap h x
  simp only [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]

/-- The tensor ideal is exactly the extension of the actual old chart ideal
under the canonical identification of the tensor chart ring with the new chart ring. -/
theorem tensorIdeal_map_tensorRingEquiv {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    {U : smallEtaleSite X} (V : smallEtaleSite X') (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    (tensorIdeal i' V h).map (tensorRingEquiv h).toRingHom =
      (sectionIdeal i' V).map (ringMap h) := by
  letI := (ringMap h).toAlgebra
  rw [tensorIdeal, Ideal.map_map, tensorRingEquiv_includeRight]

/-- The canonical tensor-cotangent map for the actual old chart ideal. -/
def tensorCotangentMap {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    {U : smallEtaleSite X} (V : smallEtaleSite X') (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    Γ(U.left.left, ⊤) ⊗[Γ(V.left.left, ⊤)] (sectionIdeal i' V).Cotangent →ₗ[Γ(U.left.left, ⊤)]
      (tensorIdeal i' V h).Cotangent :=
  letI := (ringMap h).toAlgebra
  Ideal.tensorCotangentHom Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) (sectionIdeal i' V)

/-- The comparison retains the canonical formula on pure quotient generators. -/
theorem tensorCotangentMap_tmul {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    {U : smallEtaleSite X} (V : smallEtaleSite X') (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    ∀ (t : Γ(U.left.left, ⊤)) (x : sectionIdeal i' V),
      tensorCotangentMap i' V h (t ⊗ₜ (sectionIdeal i' V).toCotangent x) =
        t • (tensorIdeal i' V h).toCotangent
          ⟨1 ⊗ₜ x.val, Ideal.mem_map_of_mem _ x.property⟩ := by
  letI := (ringMap h).toAlgebra
  exact Ideal.tensorCotangentHom_tmul Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) (sectionIdeal i' V)

/-- Surjectivity does not require the ambient morphism to be flat. -/
theorem tensorCotangentMap_surjective {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    {U : smallEtaleSite X} (V : smallEtaleSite X') (h : U.left ⟶ V.left) :
    letI := (ringMap h).toAlgebra
    Function.Surjective (tensorCotangentMap i' V h) := by
  letI := (ringMap h).toAlgebra
  exact Ideal.tensorCotangentHom_surjective Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) (sectionIdeal i' V)

/-- Flatness of the given chart square makes this specified map injective. -/
theorem tensorCotangentMap_injective {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    (g : X ⟶ X') [Flat g]
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    letI := (ringMap h).toAlgebra
    Function.Injective (tensorCotangentMap i' V h) := by
  letI := (ringMap h).toAlgebra
  letI := moduleFlat g h w
  exact Ideal.tensorCotangentHom_injective_of_flat
    Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) (sectionIdeal i' V)

/-- The inverse is selected only after proving bijectivity of the specified
mathlib map. No unproved invertibility certificate enters this construction. -/
def tensorCotangentEquiv {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    (g : X ⟶ X') [Flat g]
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    letI := (ringMap h).toAlgebra
    Γ(U.left.left, ⊤) ⊗[Γ(V.left.left, ⊤)] (sectionIdeal i' V).Cotangent ≃ₗ[Γ(U.left.left, ⊤)]
      (tensorIdeal i' V h).Cotangent := by
  letI := (ringMap h).toAlgebra
  letI := moduleFlat g h w
  exact Ideal.tensorCotangentEquiv Γ(V.left.left, ⊤) Γ(U.left.left, ⊤) (sectionIdeal i' V)

/-- The forward map of the comparison equivalence is fixed, not an arbitrary isomorphism. -/
@[simp]
theorem tensorCotangentEquiv_toLinearMap {Z' X X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    (g : X ⟶ X') [Flat g]
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    letI := (ringMap h).toAlgebra
    (tensorCotangentEquiv i' g V h w).toLinearMap = tensorCotangentMap i' V h := by
  rfl

/-! The following two named propositions are the chart bridge.  Their statements
are deliberately at the level of the fixed cokernel and of the fixed
`idealQuotientMap`; downstream code can therefore use them without replacing
either object by an arbitrary isomorphic copy. -/

theorem actualQuotient_chart_model
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    ∃ e : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
        (op V) : Type _) ≃+ (sectionIdeal i V).Cotangent,
      ∀ s, ∃ x : sectionIdeal i V,
        x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
          e (((Modules.quotientByIdeal.π
            (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
            (sectionIdeal i V).toCotangent x := by
  sorry
set_option backward.isDefEq.respectTransparency false in
/-- The generator condition uses the actual section-ideal inclusion. -/
theorem actualQuotient_chart_model_π
    {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X)
    (e : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
      (op V) : Type _) ≃+ (sectionIdeal i V).Cotangent)
    (he : ∀ s, ∃ x : sectionIdeal i V,
      x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
        e (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
          (sectionIdeal i V).toCotangent x)
    (s : (idealSheaf i).val.obj (op V)) :
    e ((Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app
      (op V) s) = (sectionIdeal i V).toCotangent ((idealSectionIso i V).hom s) := by
  obtain ⟨x, hx, hq⟩ := he s
  have hx' : x = (idealSectionIso i V).hom s := by
    apply Subtype.ext
    exact hx.trans ((chartIdealSectionsIso_hom_coe i V s).trans
      (idealSectionIso_hom_coe i V s).symm)
  exact hq.trans (congrArg (sectionIdeal i V).toCotangent hx')

set_option backward.isDefEq.respectTransparency false in
/-- A chart model with the generator formula makes the actual projection
surjective. No affine exactness assertion is needed once such a model is given. -/
theorem actualQuotient_π_surjective_of_model
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) (V : smallEtaleSite X)
    (e : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
      (op V) : Type _) ≃+ (sectionIdeal i V).Cotangent)
    (he : ∀ s, ∃ x : sectionIdeal i V,
      x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
        e (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
          (sectionIdeal i V).toCotangent x) :
    Function.Surjective ((Modules.quotientByIdeal.π
      (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) := by
  intro q
  obtain ⟨x, hx⟩ := (sectionIdeal i V).toCotangent_surjective (e q)
  refine ⟨(idealSectionIso i V).inv x, e.injective ?_⟩
  rw [actualQuotient_chart_model_π i V e he]
  simpa using hx

/-- On an affine chart every conormal section has an ideal-section representative.
This uses the affine chart-model theorem, not right exactness of arbitrary sheaf
sections. -/
theorem actualQuotient_π_surjective
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    Function.Surjective ((Modules.quotientByIdeal.π
      (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) := by
  obtain ⟨e, he⟩ := actualQuotient_chart_model i V
  exact actualQuotient_π_surjective_of_model i V e he

set_option backward.isDefEq.respectTransparency false in
theorem actualQuotient_chart_model_unique
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (e₁ e₂ : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
      (op V) : Type _) ≃+ (sectionIdeal i V).Cotangent)
    (h₁ : ∀ s, ∃ x : sectionIdeal i V,
      x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
        e₁ (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
          (sectionIdeal i V).toCotangent x)
    (h₂ : ∀ s, ∃ x : sectionIdeal i V,
      x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
        e₂ (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
          (sectionIdeal i V).toCotangent x) :
    e₁ = e₂ := by
  ext q
  obtain ⟨s, rfl⟩ := actualQuotient_π_surjective_of_model i V e₁ h₁ q
  rw [actualQuotient_chart_model_π i V e₁ h₁,
    actualQuotient_chart_model_π i V e₂ h₂]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed quotient projection, applied to a scalar in the actual section ideal. -/
def idealSectionToQuotient {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (V : smallEtaleSite X) :
    sectionIdeal i V →ₗ[Γ(V.left.left, ⊤)]
      (Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj (op V) :=
  ((Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app
    (op V)).hom ∘ₗ (idealSectionIso i V).inv.hom

set_option backward.isDefEq.respectTransparency false in
/-- The actual cokernel projection kills products of ideal sections. -/
theorem idealSectionToQuotient_mul
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] (x y : sectionIdeal i V) :
    idealSectionToQuotient i V (x * y) = 0 := by
  have hxy : (idealSectionIso i V).inv (x * y) =
      x.val • (idealSectionIso i V).inv y := by
    change (idealSectionIso i V).inv (x.val • y) = _
    exact (idealSectionIso i V).inv.hom.map_smul x.val y
  change (Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app
    (op V) ((idealSectionIso i V).inv (x * y)) = 0
  rw [hxy]
  exact Modules.quotientByIdeal_π_smul_eq_zero (idealSheafSubobject i) (idealSheaf i)
    (op V) x.val x.property ((idealSectionIso i V).inv y)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical comparison from the ordinary ideal-square quotient to the actual
sheaf quotient on an affine chart. Its direction is fixed by the ideal inclusion
and the sheaf cokernel projection. -/
def actualCotangentToQuotient
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    ModuleCat.of Γ(V.left.left, ⊤) (sectionIdeal i V).Cotangent ⟶
      (Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj (op V) :=
  ModuleCat.ofHom (Ideal.Cotangent.lift (idealSectionToQuotient i V)
    (idealSectionToQuotient_mul i V))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is cokernel descent of the specified projection on ideal sections. -/
@[simp]
theorem actualCotangentToQuotient_toCotangent
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] (x : sectionIdeal i V) :
    actualCotangentToQuotient i V ((sectionIdeal i V).toCotangent x) =
      (Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app
        (op V) ((idealSectionIso i V).inv x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison is invertible. This certificate still depends on
`actualQuotient_chart_model`, which contains the affine exactness obligation. -/
theorem actualCotangentToQuotient_isIso
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    IsIso (actualCotangentToQuotient i V) := by
  obtain ⟨e, he⟩ := actualQuotient_chart_model i V
  have h (x : (sectionIdeal i V).Cotangent) :
      e (actualCotangentToQuotient i V x) = x := by
    obtain ⟨x, rfl⟩ := (sectionIdeal i V).toCotangent_surjective x
    rw [actualCotangentToQuotient_toCotangent, actualQuotient_chart_model_π i V e he]
    simp
  letI : Mono (actualCotangentToQuotient i V) :=
    (ModuleCat.mono_iff_injective _).mpr (fun a b hab ↦ by
      simpa only [h] using congrArg e hab)
  letI : Epi (actualCotangentToQuotient i V) :=
    (ModuleCat.epi_iff_surjective _).mpr (fun q ↦ ⟨e q, e.injective (h (e q))⟩)
  exact isIso_of_mono_of_epi _

set_option backward.isDefEq.respectTransparency false in
/-- The chart model is the unique inverse of `actualCotangentToQuotient`.
Only the named invertibility certificate is used to take an inverse; no
existential chart model is chosen. -/
def actualQuotientChartIso
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    (Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj (op V) ≅
      ModuleCat.of Γ(V.left.left, ⊤) (sectionIdeal i V).Cotangent := by
  letI := actualCotangentToQuotient_isIso i V
  exact (asIso (actualCotangentToQuotient i V)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the chart model is the fixed comparison on ordinary quotients. -/
@[simp]
theorem actualQuotientChartIso_inv
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    (actualQuotientChartIso i V).inv = actualCotangentToQuotient i V := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical chart model has the required formula on actual quotient generators. -/
@[simp]
theorem actualQuotientChartIso_π
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (s : (idealSheaf i).val.obj (op V)) :
    (actualQuotientChartIso i V).hom
      ((Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app (op V) s) =
        (sectionIdeal i V).toCotangent ((idealSectionIso i V).hom s) := by
  apply (actualQuotientChartIso i V).toLinearEquiv.symm.injective
  change (actualQuotientChartIso i V).inv ((actualQuotientChartIso i V).hom _) =
    (actualQuotientChartIso i V).inv _
  rw [Iso.hom_inv_id_apply, actualQuotientChartIso_inv]
  exact ((actualCotangentToQuotient_toCotangent i V ((idealSectionIso i V).hom s)).trans
    (congrArg ((Modules.quotientByIdeal.π (idealSheafSubobject i)
      (idealSheaf i)).val.app (op V)) (Iso.hom_inv_id_apply (idealSectionIso i V) s))).symm

/-- Pull back a chart section by the adjunction unit, then restrict it along
an actual chart of the fibre product. No inverse or existence certificate is used. -/
def pullbackChartSection {X X' : AlgebraicSpace S} (g : X ⟶ X')
    (M : X'.Modules) {U : smallEtaleSite X} (V : smallEtaleSite X')
    (k : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange g).obj V)
    (s : M.val.obj (op V)) : ((Modules.pullback g).obj M).val.obj (op U) :=
  RelativeProj.ofUnderlyingSection ((Modules.pullback g).obj M)
    (RelativeProj.moduleChartValue g ((Modules.pullback g).obj M) V
      (StructuredArrow.mk k.op)
      (((Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op V) s))

/-- In a cartesian square of closed immersions the actual affine chart ideal
is the extension along the specified chart ring homomorphism. -/
theorem actualIdeal_eq_map
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback f i i' g)
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    sectionIdeal i U = (sectionIdeal i' V).map (ringMap h) := by
  sorry

/-- All three models are constrained by scalar generator formulas: the old
quotient by its kernel inclusion, its pullback by the adjunction unit along
`k`, and the new quotient by the inverse image under `tensorRingEquiv`.
The equation on `k` specifies its projection to the old chart, so that its
ring map is precisely `ringMap h`. No bare existential isomorphism is used. -/
theorem idealQuotientMap_chart_tensor_formula
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback f i i' g)
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom)
    (k : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange g).obj V)
    (hk : k.left ≫ etaleBaseChangeSnd g V = yoneda.map h) :
    letI := (ringMap h).toAlgebra
      ∃ eV : ((Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i')).val.obj
          (op V) : Type _) ≃+ (sectionIdeal i' V).Cotangent,
      ∃ e : (((Modules.pullback g).obj
        (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i'))).val.obj
          (op U) : Type _) ≃+
        (Γ(U.left.left, ⊤) ⊗[Γ(V.left.left, ⊤)]
          (sectionIdeal i' V).Cotangent),
      ∃ e' : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
        (op U) : Type _) ≃+ (tensorIdeal i' V h).Cotangent,
        (∀ s, ∃ x : sectionIdeal i' V,
          x.val = ((chartIdealSectionsIso i' (op V)).hom s).val ∧
          eV ((Modules.quotientByIdeal.π (idealSheafSubobject i')
            (idealSheaf i')).val.app (op V) s) = (sectionIdeal i' V).toCotangent x) ∧
        (∀ (t : Γ(U.left.left, ⊤)) s,
          e ((show (structureSheaf X).obj.obj (op U) from t) • pullbackChartSection g
            (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i')) V k s) =
              t ⊗ₜ eV s) ∧
        (∀ s, ∃ x : tensorIdeal i' V h,
          tensorRingEquiv h x.val = ((chartIdealSectionsIso i (op U)).hom s).val ∧
          e' ((Modules.quotientByIdeal.π (idealSheafSubobject i)
            (idealSheaf i)).val.app (op U) s) = (tensorIdeal i' V h).toCotangent x) ∧
        (∀ x, e' (((idealQuotientMap sq.toCommSq).val.app (op U)) (e.symm x)) =
          tensorCotangentMap i' V h x) := by
  sorry

/-- Flatness makes the fixed quotient comparison bijective on a specified
pair of affine charts. The chart equivalences are eliminated only in this
proposition; they are not used to choose any global inverse data. -/
theorem idealQuotientMap_chart_bijective
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g]
    (sq : IsPullback f i i' g)
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom)
    (k : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange g).obj V)
    (hk : k.left ≫ etaleBaseChangeSnd g V = yoneda.map h) :
    Function.Bijective ((idealQuotientMap sq.toCommSq).val.app (op U)) := by
  letI := (ringMap h).toAlgebra
  obtain ⟨eV, e, e', _, _, _, hmap⟩ :=
    idealQuotientMap_chart_tensor_formula sq V h w k hk
  have hformula (s) :
      e' ((idealQuotientMap sq.toCommSq).val.app (op U) s) =
        tensorCotangentMap i' V h (e s) := by
    simpa only [AddEquiv.symm_apply_apply] using hmap (e s)
  constructor
  · intro x y hxy
    apply e.injective
    apply tensorCotangentMap_injective i' g V h w
    rw [← hformula, ← hformula, hxy]
  · intro y
    obtain ⟨x, hx⟩ := tensorCotangentMap_surjective i' V h (e' y)
    exact ⟨e.symm x, e'.injective ((hmap x).trans hx)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The square itself supplies the chart arrow to the fibre product. -/
theorem idealQuotientMap_affineSquare_bijective
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g]
    (sq : IsPullback f i i' g)
    {U : smallEtaleSite X} (V : smallEtaleSite X')
    [IsAffine U.left.left] [IsAffine V.left.left] (h : U.left ⟶ V.left)
    (w : U.hom ≫ g = yoneda.map h ≫ V.hom) :
    Function.Bijective ((idealQuotientMap sq.toCommSq).val.app (op U)) := by
  let k : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange g).obj V :=
    MorphismProperty.Over.homMk
      (pullback.lift (f := homFunctor g) (g := homFunctor V.hom)
        U.hom (ofOverMap h) w)
      (by
        change pullback.lift (f := homFunctor g) (g := homFunctor V.hom)
          U.hom (ofOverMap h) w ≫
            pullback.fst (homFunctor g) (homFunctor V.hom) = U.hom
        exact pullback.lift_fst _ _ _)
  apply idealQuotientMap_chart_bijective sq V h w k
  change pullback.lift (f := homFunctor g) (g := homFunctor V.hom)
    U.hom (ofOverMap h) w ≫
      pullback.snd (homFunctor g) (homFunctor V.hom) = yoneda.map h
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The chart generator identification is compatible with restriction maps. -/
theorem actualQuotient_chart_model_restrict
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : smallEtaleSite X} [IsAffine U.left.left] [IsAffine V.left.left]
    (k : U ⟶ V)
    (eU : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
      (op U) : Type _) ≃+ (sectionIdeal i U).Cotangent)
    (eV : ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj
      (op V) : Type _) ≃+ (sectionIdeal i V).Cotangent)
    (hU : ∀ s, ∃ x : sectionIdeal i U,
      x.val = ((chartIdealSectionsIso i (op U)).hom s).val ∧
        eU (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op U)) s) =
          (sectionIdeal i U).toCotangent x)
    (hV : ∀ s, ∃ x : sectionIdeal i V,
      x.val = ((chartIdealSectionsIso i (op V)).hom s).val ∧
        eV (((Modules.quotientByIdeal.π
          (idealSheafSubobject i) (idealSheaf i)).val.app (op V)) s) =
          (sectionIdeal i V).toCotangent x) :
    ∀ s, eU (((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.map
      k.op) s) = cotangentRestriction i k (eV s)  := by
  letI := k.left.left.appTop.hom.toAlgebra
  intro q
  obtain ⟨s, rfl⟩ := actualQuotient_π_surjective_of_model i V eV hV q
  rw [← PresheafOfModules.naturality_apply
    (Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val k.op s]
  rw [actualQuotient_chart_model_π i U eU hU,
    actualQuotient_chart_model_π i V eV hV, cotangentRestriction_toCotangent]
  congr 1
  apply Subtype.ext
  exact (idealSectionIso_hom_coe i U _).trans
    ((PresheafOfModules.naturality_apply (idealSheafι i).val k.op s).trans
      (congrArg k.left.left.appTop (idealSectionIso_hom_coe i V s).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction compatibility for the specified canonical chart models, with
no chart-model parameter supplied by the caller. -/
theorem actualQuotientChartIso_restrict
    {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : smallEtaleSite X} [IsAffine U.left.left] [IsAffine V.left.left]
    (k : U ⟶ V)
    (s : (Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.obj (op V)) :
    (actualQuotientChartIso i U).hom
      ((Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.map k.op s) =
        cotangentRestriction i k ((actualQuotientChartIso i V).hom s) := by
  exact actualQuotient_chart_model_restrict i k
    (CategoryTheory.Iso.toLinearEquiv (R := Γ(U.left.left, ⊤))
      (actualQuotientChartIso i U)).toAddEquiv
    (CategoryTheory.Iso.toLinearEquiv (R := Γ(V.left.left, ⊤))
      (actualQuotientChartIso i V)).toAddEquiv
    (fun t ↦ ⟨(idealSectionIso i U).hom t,
      (idealSectionIso_hom_coe i U t).trans (chartIdealSectionsIso_hom_coe i U t).symm,
      actualQuotientChartIso_π i U t⟩)
    (fun t ↦ ⟨(idealSectionIso i V).hom t,
      (idealSectionIso_hom_coe i V t).trans (chartIdealSectionsIso_hom_coe i V t).symm,
      actualQuotientChartIso_π i V t⟩) s

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.FlatCharts
