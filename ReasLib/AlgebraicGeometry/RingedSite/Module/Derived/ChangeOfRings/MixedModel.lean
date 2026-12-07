module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat

/-! # The mixed change-of-rings comparison before localization

The two bicomplexes use the specified tensor-and-sheafification scalar extension.
Their comparison has the explicit termwise forward and inverse maps.  Totalization
uses Mathlib's direct sums and Koszul differential; no derived mate is imported.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules.RingedSite
open HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace SheafOfModules.TensorScalarExtension.Commutative.MixedModel

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R S : Sheaf J CommRingCat.{w}}

abbrev Modules (R : Sheaf J CommRingCat.{w}) := SheafOfModules.{w} (sourceRing (R := R))
abbrev Complex (R : Sheaf J CommRingCat.{w}) := CochainComplex (Modules R) ℤ

local instance modulesMonoidal (R : Sheaf J CommRingCat.{w}) : MonoidalCategory (Modules R) :=
  SheafOfModules.RingedSite.moduleMonoidalCategory R

abbrev extension (α : R ⟶ S) := scalarExtension α
abbrev restriction (α : R ⟶ S) := SheafOfModules.restrictScalars (scalarMap α)

/-- The concrete tensor/sheafification left adjoint preserves zero maps. -/
theorem extension_preservesZero (α : R ⟶ S) : (extension α).PreservesZeroMorphisms := by
  letI := (adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := S))).isLeftAdjoint
  infer_instance

local instance extensionZero (α : R ⟶ S) : (extension α).PreservesZeroMorphisms :=
  extension_preservesZero α
local instance restrictionZero (α : R ⟶ S) : (restriction α).PreservesZeroMorphisms where
  map_zero _ _ := rfl

abbrev extendComplex (α : R ⟶ S) := (extension α).mapHomologicalComplex (up ℤ)
abbrev restrictComplex (α : R ⟶ S) := (restriction α).mapHomologicalComplex (up ℤ)

local instance restrictComplexZero (α : R ⟶ S) : (restrictComplex α).PreservesZeroMorphisms where
  map_zero _ _ := by ext n; rfl

/-- The specified tensor/sheafification extension is ordinary same-site pullback,
via the canonical scalar-extension comparison. -/
def extensionPullbackIso (α : R ⟶ S)
    [UnivLE.{max u v, w}] :
    extension α ≅ RingedSite.Hom.modulePullback
      (SheafOfModules.RingedSite.sameSiteHom α) := by
  exact (canonicalIso (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := S))) ≪≫
    (SheafOfModules.RingedSite.pullbackExtendIso α).symm

/-- The same specified comparison on cochain representatives. -/
def extensionPullbackComplexIso (α : R ⟶ S) [UnivLE.{max u v, w}] :
    extendComplex α ≅ RingedSite.Hom.modulePullbackComplex (sameSiteHom α) :=
  NatIso.mapHomologicalComplex (extensionPullbackIso α) (up ℤ)

@[simp]
theorem extensionPullbackComplexIso_hom_f (α : R ⟶ S) [UnivLE.{max u v, w}]
    (P : Complex R) (n : ℤ) :
    ((extensionPullbackComplexIso α).hom.app P).f n =
      (extensionPullbackIso α).hom.app (P.X n) := rfl

/-- Source bicomplex: `Pᵖ ⊗_R restriction(Mᑫ)`. -/
abbrev source (α : R ⟶ S) (P : Complex R) (M : Complex S) :=
  (((curriedTensor (Modules R)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj P).obj
    ((restrictComplex α).obj M)

/-- Target bicomplex over S before restriction. -/
abbrev targetOverS (α : R ⟶ S) (P : Complex R) (M : Complex S) :=
  (((curriedTensor (Modules S)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
    ((extendComplex α).obj P)).obj M

/-- Target bicomplex viewed over R by termwise restriction of scalars. -/
abbrev target (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    HomologicalComplex₂ (Modules R) (up ℤ) (up ℤ) :=
  ((restrictComplex α).mapHomologicalComplex (up ℤ)).obj (targetOverS α P M)

/-- Both component maps are the previously constructed mixed tensor maps. -/
def bicomplexIso (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    source α P M ≅ target α P M := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦
    HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ mixedProjectionFormulaIso α (P.X p) (M.X q)) ?_) ?_
  · rename_i p
    intro q q' h
    simpa [source, target, targetOverS, restrictComplex, extendComplex, restriction, extension,
      Functor.mapHomologicalComplex, Functor.mapBifunctorHomologicalComplex,
      Functor.mapBifunctorHomologicalComplexObj, HomologicalComplex₂.ofGradedObject] using
      (mixedProjectionFormulaHom_naturality α (𝟙 (P.X p)) (M.d q q')).symm
  · intro p p' h
    ext q : 1
    simpa [source, target, targetOverS, restrictComplex, extendComplex, restriction, extension,
      Functor.mapHomologicalComplex, Functor.mapBifunctorHomologicalComplex,
      Functor.mapBifunctorHomologicalComplexObj, HomologicalComplex₂.ofGradedObject] using
      (mixedProjectionFormulaHom_naturality α (P.d p p') (𝟙 (M.X q))).symm

@[simp] theorem bicomplexIso_hom_component (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q : ℤ) : ((bicomplexIso α P M).hom.f p).f q =
      mixedProjectionFormulaHom α (P.X p) (M.X q) := rfl

@[simp] theorem bicomplexIso_inv_component (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q : ℤ) : ((bicomplexIso α P M).inv.f p).f q =
      mixedProjectionFormulaInv α (P.X p) (M.X q) := rfl

/-- Each forward component retains the specified scalar-extension counit normalization. -/
theorem bicomplexIso_hom_mate (α : R ⟶ S) (P : Complex R) (M : Complex S) (p q : ℤ) :
    ((adjunction (scalarMap α) (source_mul_comm (R := R))
      (target_mul_comm (R' := S))).homEquiv _ _).symm
        (((bicomplexIso α P M).hom.f p).f q) =
      (tensorIso α (P.X p) ((restriction α).obj (M.X q))).inv ≫
        (𝟙 ((extension α).obj (P.X p)) ⊗ₘ
          (adjunction (scalarMap α) (source_mul_comm (R := R))
            (target_mul_comm (R' := S))).counit.app (M.X q)) :=
  mixedProjectionFormulaHom_spec α (P.X p) (M.X q)

/-- Horizontal differential compatibility on every bidegree. -/
theorem bicomplexIso_hom_comm₁ (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p p' q : ℤ) :
    ((bicomplexIso α P M).hom.f p).f q ≫ ((target α P M).d p p').f q =
      ((source α P M).d p p').f q ≫ ((bicomplexIso α P M).hom.f p').f q :=
  congrArg (fun f ↦ f.f q) ((bicomplexIso α P M).hom.comm p p')

/-- Vertical differential compatibility on every bidegree. -/
theorem bicomplexIso_hom_comm₂ (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q q' : ℤ) :
    ((bicomplexIso α P M).hom.f p).f q ≫ ((target α P M).X p).d q q' =
      ((source α P M).X p).d q q' ≫ ((bicomplexIso α P M).hom.f p).f q' :=
  ((bicomplexIso α P M).hom.f p).comm q q'

/-- Reverse horizontal differential compatibility on every bidegree. -/
theorem bicomplexIso_inv_comm₁ (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p p' q : ℤ) :
    ((bicomplexIso α P M).inv.f p).f q ≫ ((source α P M).d p p').f q =
      ((target α P M).d p p').f q ≫ ((bicomplexIso α P M).inv.f p').f q :=
  congrArg (fun f ↦ f.f q) ((bicomplexIso α P M).inv.comm p p')

/-- Reverse vertical differential compatibility on every bidegree. -/
theorem bicomplexIso_inv_comm₂ (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q q' : ℤ) :
    ((bicomplexIso α P M).inv.f p).f q ≫ ((source α P M).X p).d q q' =
      ((target α P M).X p).d q q' ≫ ((bicomplexIso α P M).inv.f p).f q' :=
  ((bicomplexIso α P M).inv.f p).comm q q'

/-- The source bicomplex map for specified maps of both input complexes. -/
def sourceMap (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) : source α P M ⟶ source α Q N :=
  let B := (curriedTensor (Modules R)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)
  (B.map f).app _ ≫ (B.obj Q).map ((restrictComplex α).map g)

/-- The target map before applying restriction of scalars. -/
def targetOverSMap (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) : targetOverS α P M ⟶ targetOverS α Q N :=
  let B := (curriedTensor (Modules S)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)
  (B.map ((extendComplex α).map f)).app M ≫ (B.obj ((extendComplex α).obj Q)).map g

/-- The target map is the actual image of the extended source map and target map. -/
def targetMap (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) : target α P M ⟶ target α Q N :=
  let B := (curriedTensor (Modules S)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)
  ((restrictComplex α).mapHomologicalComplex (up ℤ)).map
    ((B.map ((extendComplex α).map f)).app M ≫ (B.obj ((extendComplex α).obj Q)).map g)

/-- Naturality includes any specified augmentation, without choosing resolution maps. -/
theorem bicomplexIso_hom_naturality (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) :
    sourceMap α f g ≫ (bicomplexIso α Q N).hom =
      (bicomplexIso α P M).hom ≫ targetMap α f g := by
  ext p q : 2
  simpa [sourceMap, targetMap, source, target, targetOverS, restrictComplex, extendComplex, restriction, extension,
    Functor.mapHomologicalComplex, Functor.mapBifunctorHomologicalComplex,
    Functor.mapBifunctorHomologicalComplexObj, HomologicalComplex₂.ofGradedObject,
    tensorHom_def, Functor.map_comp, Category.assoc] using
    mixedProjectionFormulaHom_naturality α (f.f p) (g.f q)

/-- The preceding naturality equation after evaluating one displayed bidegree.
This is the tensorator naturality used by the direct-sum maps below. -/
theorem tensorIso_naturality (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) (p q : ℤ) :
    ((sourceMap α f g).f p).f q ≫ ((bicomplexIso α Q N).hom.f p).f q =
      ((bicomplexIso α P M).hom.f p).f q ≫ ((targetMap α f g).f p).f q := by
  exact congrArg (fun k ↦ (k.f p).f q) (bicomplexIso_hom_naturality α f g)

/-- Reverse naturality is forced by the two explicit inverse laws. -/
theorem bicomplexIso_inv_naturality (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (f : P ⟶ Q) (g : M ⟶ N) :
    targetMap α f g ≫ (bicomplexIso α Q N).inv =
      (bicomplexIso α P M).inv ≫ sourceMap α f g := by
  apply (cancel_mono (bicomplexIso α Q N).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [bicomplexIso_hom_naturality]
  simp

/-- Pure-tensor computation of every forward bidegree component. -/
theorem bicomplexIso_hom_tensorSection (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q : ℤ) (U : Cᵒᵖ) (x : (P.X p).val.obj U) (y : (M.X q).val.obj U) :
    (((bicomplexIso α P M).hom.f p).f q).val.app U
        (tensorSection R U x y) =
      tensorSection S U
        (((adjunction (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := S))).unit.app (P.X p)).val.app U x) y :=
  mixedProjectionFormulaHom_tensorSection α (P.X p) (M.X q) U x y

/-- Reverse bidegree computation on a scalar-extension generator. -/
theorem bicomplexIso_inv_tensorSection (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q : ℤ) (U : Cᵒᵖ) (a : S.obj.obj U)
    (x : (P.X p).val.obj U) (y : (M.X q).val.obj U) :
    (((bicomplexIso α P M).inv.f p).f q).val.app U
        (tensorSection S U
          (scalarTensorSection (scalarMap α) (source_mul_comm (R := R))
            (target_mul_comm (R' := S)) (P.X p) U a x) y) =
      tensorSection R U x (a • y) :=
  mixedProjectionFormulaInv_tensorSection α (P.X p) (M.X q) U a x y

section Total
variable [UnivLE.{max u v, w}]

/-- The diagonal coproduct used by the source total is the actual discrete coproduct
in the sheaf category.  Keeping this instance explicit prevents totalization from
silently relying on a larger ambient `HasColimits` instance. -/
theorem source_hasTotal (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    (source α P M).HasTotal (up ℤ) := by
  intro n
  let I := Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {n})
  letI : HasColimitsOfShape I (Sheaf J AddCommGrpCat.{w}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
  exact HasColimitsOfShape.has_colimit _

/-- The target total has the same explicit diagonal coproduct construction after
restriction of scalars. -/
theorem target_hasTotal (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    (target α P M).HasTotal (up ℤ) := by
  intro n
  let I := Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {n})
  letI : HasColimitsOfShape I (Sheaf J AddCommGrpCat.{w}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
  exact HasColimitsOfShape.has_colimit _

/- The generic local instance is retained for the abbreviations below.  Its
   proof is the same explicit sheaf coproduct construction as the two public
   pointwise certificates above. -/
local instance hasTotal (K : HomologicalComplex₂ (Modules R) (up ℤ) (up ℤ)) :
    K.HasTotal (up ℤ) := by
  intro n
  let I := Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {n})
  letI : HasColimitsOfShape I (Sheaf J AddCommGrpCat.{w}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
  exact HasColimitsOfShape.has_colimit _

abbrev sourceTotal (α : R ⟶ S) (P : Complex R) (M : Complex S) := (source α P M).total (up ℤ)
abbrev targetTotal (α : R ⟶ S) (P : Complex R) (M : Complex S) := (target α P M).total (up ℤ)

/-- The canonical comparison from the total of the restricted target to the
restriction of its total. Its components are induced by the coproduct inclusions. -/
def restrictionTotalHom (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    targetTotal α P M ⟶
      (restrictComplex α).obj ((targetOverS α P M).total (up ℤ)) :=
  HomologicalComplex₂.Total.Map.Comparison.hom (restriction α)
    (targetOverS α P M) (up ℤ)

@[reassoc]
theorem restrictionTotalHom_ι (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q n : ℤ) (h : p + q = n) :
    (target α P M).ιTotal (up ℤ) p q n h ≫
        (restrictionTotalHom α P M).f n =
      (restriction α).map ((targetOverS α P M).ιTotal (up ℤ) p q n h) :=
  HomologicalComplex₂.Total.Map.Comparison.ι_hom (restriction α)
    (targetOverS α P M) (up ℤ) p q n h

/-- The restriction/total comparison commutes with the specified maps, hence
with the chosen augmentations in either input. -/
@[reassoc]
theorem restrictionTotalHom_naturality (α : R ⟶ S)
    {P Q : Complex R} {M N : Complex S} (f : P ⟶ Q) (g : M ⟶ N) :
    HomologicalComplex₂.total.map (targetMap α f g) (up ℤ) ≫
        restrictionTotalHom α Q N =
      restrictionTotalHom α P M ≫ (restrictComplex α).map
        (HomologicalComplex₂.total.map (targetOverSMap α f g) (up ℤ)) :=
  HomologicalComplex₂.Total.Map.Comparison.naturality (restriction α) (up ℤ)
    (targetOverSMap α f g)

/-- The forward chain map is the total of the displayed bidegree maps. -/
noncomputable def totalHom (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    sourceTotal α P M ⟶ targetTotal α P M :=
  HomologicalComplex₂.total.map (bicomplexIso α P M).hom (up ℤ)

/-- The reverse chain map is the total of the displayed bidegree inverse maps. -/
noncomputable def totalInv (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    targetTotal α P M ⟶ sourceTotal α P M :=
  HomologicalComplex₂.total.map (bicomplexIso α P M).inv (up ℤ)

/-- Totalization packages the two explicit chain maps into an isomorphism. -/
noncomputable def totalIso (α : R ⟶ S) (P : Complex R) (M : Complex S) :
    sourceTotal α P M ≅ targetTotal α P M where
  hom := totalHom α P M
  inv := totalInv α P M
  hom_inv_id := by
    dsimp [totalHom, totalInv]
    rw [← HomologicalComplex₂.total.map_comp, (bicomplexIso α P M).hom_inv_id,
      HomologicalComplex₂.total.map_id]
  inv_hom_id := by
    dsimp [totalHom, totalInv]
    rw [← HomologicalComplex₂.total.map_comp, (bicomplexIso α P M).inv_hom_id,
      HomologicalComplex₂.total.map_id]

@[reassoc]
theorem totalIso_hom_ι (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q n : ℤ) (h : p + q = n) :
    (source α P M).ιTotal (up ℤ) p q n h ≫ (totalIso α P M).hom.f n =
      mixedProjectionFormulaHom α (P.X p) (M.X q) ≫
        (target α P M).ιTotal (up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map (source α P M) (target α P M) (bicomplexIso α P M).hom (up ℤ) p q n h

@[reassoc]
theorem totalIso_inv_ι (α : R ⟶ S) (P : Complex R) (M : Complex S)
    (p q n : ℤ) (h : p + q = n) :
    (target α P M).ιTotal (up ℤ) p q n h ≫ (totalIso α P M).inv.f n =
      mixedProjectionFormulaInv α (P.X p) (M.X q) ≫
        (source α P M).ιTotal (up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map (target α P M) (source α P M) (bicomplexIso α P M).inv (up ℤ) p q n h

theorem totalIso_hom_d (α : R ⟶ S) (P : Complex R) (M : Complex S) (n n' : ℤ) :
    (totalIso α P M).hom.f n ≫ (targetTotal α P M).d n n' =
      (sourceTotal α P M).d n n' ≫ (totalIso α P M).hom.f n' :=
  (totalIso α P M).hom.comm n n'

theorem totalIso_inv_d (α : R ⟶ S) (P : Complex R) (M : Complex S) (n n' : ℤ) :
    (totalIso α P M).inv.f n ≫ (sourceTotal α P M).d n n' =
      (targetTotal α P M).d n n' ≫ (totalIso α P M).inv.f n' :=
  (totalIso α P M).inv.comm n n'

/-- Mathlib's Koszul rule on a direct-sum summand. This applies to both the
source and target bicomplexes, with horizontal sign 1 and vertical sign (-1)^p. -/
theorem total_d_ι (K : HomologicalComplex₂ (Modules R) (up ℤ) (up ℤ)) (p q : ℤ) :
    K.ιTotal (up ℤ) p q (p + q) rfl ≫ (K.total (up ℤ)).d (p + q) (p + q + 1) =
      (K.d p (p + 1)).f q ≫
          K.ιTotal (up ℤ) (p + 1) q (p + q + 1) (by change p + 1 + q = p + q + 1; omega) +
        p.negOnePow • ((K.X p).d q (q + 1) ≫
          K.ιTotal (up ℤ) p (q + 1) (p + q + 1) (by change p + (q + 1) = p + q + 1; omega)) := by
  change _ ≫ (K.D₁ (up ℤ) _ _ + K.D₂ (up ℤ) _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq K (up ℤ) (by rfl : (up ℤ).Rel p (p + 1)) q _ (by change p + 1 + q = p + q + 1; omega),
    HomologicalComplex₂.d₂_eq K (up ℤ) p (by rfl : (up ℤ).Rel q (q + 1)) _ (by change p + (q + 1) = p + q + 1; omega)]
  change (1 : ℤˣ) • _ + _ = _
  simp

/-- Forward naturality of the actual total maps for specified augmentation maps. -/
theorem augmentation_hom (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (εP : P ⟶ Q) (εM : M ⟶ N) :
    HomologicalComplex₂.total.map (sourceMap α εP εM) (up ℤ) ≫ (totalIso α Q N).hom =
      (totalIso α P M).hom ≫ HomologicalComplex₂.total.map (targetMap α εP εM) (up ℤ) := by
  simpa [totalIso, totalHom, ← HomologicalComplex₂.total.map_comp] using
    congrArg (fun f ↦ HomologicalComplex₂.total.map f (up ℤ))
      (bicomplexIso_hom_naturality α εP εM)

/-- The reverse total map commutes with the same specified augmentations. -/
theorem augmentation_inv (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (εP : P ⟶ Q) (εM : M ⟶ N) :
    HomologicalComplex₂.total.map (targetMap α εP εM) (up ℤ) ≫ (totalIso α Q N).inv =
      (totalIso α P M).inv ≫ HomologicalComplex₂.total.map (sourceMap α εP εM) (up ℤ) := by
  simpa [totalIso, totalInv, ← HomologicalComplex₂.total.map_comp] using
    congrArg (fun f ↦ HomologicalComplex₂.total.map f (up ℤ))
      (bicomplexIso_inv_naturality α εP εM)

/-- Augmentation naturality on every direct-sum injection.  Thus the total
comparison is checked on the actual coproduct generators, rather than only by
the extensional equality of chain maps. -/
@[reassoc]
theorem augmentation_hom_ι (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (εP : P ⟶ Q) (εM : M ⟶ N) (p q n : ℤ)
    (h : p + q = n) :
    (source α P M).ιTotal (up ℤ) p q n h ≫
        (HomologicalComplex₂.total.map (sourceMap α εP εM) (up ℤ) ≫
          (totalIso α Q N).hom).f n =
      (source α P M).ιTotal (up ℤ) p q n h ≫
        ((totalIso α P M).hom ≫
          HomologicalComplex₂.total.map (targetMap α εP εM) (up ℤ)).f n := by
  exact congrArg (fun k ↦ (source α P M).ιTotal (up ℤ) p q n h ≫ k.f n)
    (augmentation_hom α εP εM)

@[reassoc]
theorem augmentation_inv_ι (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (εP : P ⟶ Q) (εM : M ⟶ N) (p q n : ℤ)
    (h : p + q = n) :
    (target α P M).ιTotal (up ℤ) p q n h ≫
        (HomologicalComplex₂.total.map (targetMap α εP εM) (up ℤ) ≫
          (totalIso α Q N).inv).f n =
      (target α P M).ιTotal (up ℤ) p q n h ≫
        ((totalIso α P M).inv ≫
          HomologicalComplex₂.total.map (sourceMap α εP εM) (up ℤ)).f n := by
  exact congrArg (fun k ↦ (target α P M).ιTotal (up ℤ) p q n h ≫ k.f n)
    (augmentation_inv α εP εM)

/-- Named augmentation naturality interface with its direct proof. -/
theorem augmentation_naturality (α : R ⟶ S) {P Q : Complex R} {M N : Complex S}
    (εP : P ⟶ Q) (εM : M ⟶ N) :
    HomologicalComplex₂.total.map (sourceMap α εP εM) (up ℤ) ≫
        (totalIso α Q N).hom =
      (totalIso α P M).hom ≫
        HomologicalComplex₂.total.map (targetMap α εP εM) (up ℤ) := by
  simpa [totalIso, totalHom, ← HomologicalComplex₂.total.map_comp] using
    congrArg (fun f ↦ HomologicalComplex₂.total.map f (up ℤ))
      (bicomplexIso_hom_naturality α εP εM)

/-- The comparison for a specified K-flat source model and an arbitrary target complex.
K-flatness is used by localization consumers, not by the termwise isomorphism. -/
def kFlatTotalIso (α : R ⟶ S) (P : Complex R) (_hP : P.IsKFlat) (M : Complex S) :
    sourceTotal α P M ≅ targetTotal α P M := totalIso α P M

/-- A specified bounded-above source model; no boundedness of the target is required. -/
def boundedAboveTotalIso (α : R ⟶ S) (P : Complex R) (_hP : P.IsKFlat)
    (a : ℤ) (_ha : ∀ n, a < n → IsZero (P.X n)) (M : Complex S) :
    sourceTotal α P M ≅ targetTotal α P M := totalIso α P M

/-- All degree-zero coefficient objects, including quotient kernel modules, are allowed. -/
def singleTotalIso (α : R ⟶ S) (P : Complex R) (N : Modules S) :
    sourceTotal α P ((HomologicalComplex.single (Modules S) (up ℤ) 0).obj N) ≅
      targetTotal α P ((HomologicalComplex.single (Modules S) (up ℤ) 0).obj N) :=
  totalIso α P _

/-- The structure sheaf concentrated in degree zero. -/
def structureSingleTotalIso (α : R ⟶ S) (P : Complex R) :=
  singleTotalIso α P (SheafOfModules.unit (sourceRing (R := S)))

/-- A kernel ideal over the target ring, concentrated in degree zero. -/
def kernelIdealSingleTotalIso {T : Sheaf J CommRingCat.{w}}
    (α : R ⟶ S) (π : S ⟶ T) (P : Complex R) :=
  singleTotalIso α P (SheafOfModules.RingedSite.KernelIdeal.sheaf π)

/-- The square-zero kernel descended to the target coefficient ring.  The certificate
concerns the specified quotient comparison, rather than an arbitrary ring isomorphism. -/
def squareZeroKernelSingleTotalIso
    [HasWeakSheafify J CommRingCat.{w}] [J.WEqualsLocallyBijective CommRingCat.{w}]
    (α : R ⟶ S) (hSq : SheafOfModules.RingedSite.KernelIdeal.IsSquareZero α)
    (hQuot : IsIso (SheafOfModules.RingedSite.KernelIdeal.quotientComparison α))
    (P : Complex R) :=
  singleTotalIso α P (SheafOfModules.RingedSite.KernelIdeal.IsSquareZero.targetModule hSq hQuot)

/-- The augmentation square for a displayed K-flat resolution of L. -/
theorem kFlatAugmentation_hom (α : R ⟶ S) (P L : Complex R) (_hP : P.IsKFlat)
    (ε : P ⟶ L) [∀ n, P.HasHomology n] [∀ n, L.HasHomology n] [QuasiIso ε] (M : Complex S) :
    HomologicalComplex₂.total.map (sourceMap α ε (𝟙 M)) (up ℤ) ≫ (totalIso α L M).hom =
      (kFlatTotalIso α P _hP M).hom ≫
        HomologicalComplex₂.total.map (targetMap α ε (𝟙 M)) (up ℤ) :=
  augmentation_hom α ε (𝟙 M)

/-- A bounded-above L with any displayed K-flat resolution P; the comparison itself
requires no bound on P or on M. -/
theorem boundedAboveAugmentation_hom (α : R ⟶ S) (P L : Complex R) (hP : P.IsKFlat)
    (ε : P ⟶ L) [∀ n, P.HasHomology n] [∀ n, L.HasHomology n] [QuasiIso ε] (a : ℤ) (_hL : ∀ n, a < n → IsZero (L.X n))
    (M : Complex S) :
    HomologicalComplex₂.total.map (sourceMap α ε (𝟙 M)) (up ℤ) ≫ (totalIso α L M).hom =
      (kFlatTotalIso α P hP M).hom ≫
        HomologicalComplex₂.total.map (targetMap α ε (𝟙 M)) (up ℤ) :=
  kFlatAugmentation_hom α P L hP ε M

end Total
end SheafOfModules.TensorScalarExtension.Commutative.MixedModel

/-!
The coefficient-lift presentation uses the same direct-sum construction in the
independent section universe.  It is kept in a separate namespace because its
first input is a right module over a possibly noncommutative ring sheaf, whereas
the preceding presentation is the same-site commutative scalar extension.
-/

namespace RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.MixedModel

@[expose] public section
open CategoryTheory CategoryTheory.Limits ComplexShape
open HomologicalComplex
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.Noncommutative
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe z

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [UnivLE.{max u v, max w z}]
variable [HasSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

abbrev RightComplex (R : Sheaf J RingCat.{w}) :=
  CochainComplex
    (SheafOfModules.RingedSite.Noncommutative.RightModule.{u, v, w, max w z} R) ℤ

abbrev LiftComplex (R : Sheaf J RingCat.{w}) :=
  CochainComplex
    (SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) ℤ

abbrev source (P : RightComplex R) (N : LiftComplex R) :=
  (((SheafOfModules.RingedSite.Tensor.Relative.curried.{u, v, w, max w z} R).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)).obj P).obj
    (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.mapHomologicalComplex
      (up ℤ)).obj N)

abbrev target (P : RightComplex R) (N : LiftComplex R) :=
  (((SheafOfModules.RingedSite.Tensor.Relative.curried.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)).obj
      (((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
        R).functor.mapHomologicalComplex (up ℤ)).obj P)).obj N

/-- The coefficient-lift comparison is the specified tensor comparison in every
 bidegree, with no derived or existential map involved. -/
def bicomplexIso (P : RightComplex R) (N : LiftComplex R) :
    source P N ≅ target P N :=
  RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorBicomplexIso R P N

/-- Explicit diagonal coproducts for the source bicomplex. -/
theorem source_hasTotal (P : RightComplex R) (N : LiftComplex R) :
    (source P N).HasTotal (up ℤ) := by
  intro n
  let I := Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {n})
  letI : HasColimitsOfShape I (Sheaf J AddCommGrpCat.{max w z}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{max w z})
  exact HasColimitsOfShape.has_colimit _

/-- Explicit diagonal coproducts for the coefficient-lift target bicomplex. -/
theorem target_hasTotal (P : RightComplex R) (N : LiftComplex R) :
    (target P N).HasTotal (up ℤ) := by
  intro n
  let I := Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {n})
  letI : HasColimitsOfShape I (Sheaf J AddCommGrpCat.{max w z}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{max w z})
  exact HasColimitsOfShape.has_colimit _

local instance sourceHasTotal (P : RightComplex R) (N : LiftComplex R) :
    (source P N).HasTotal (up ℤ) := source_hasTotal P N

local instance targetHasTotal (P : RightComplex R) (N : LiftComplex R) :
    (target P N).HasTotal (up ℤ) := target_hasTotal P N

abbrev sourceTotal (P : RightComplex R) (N : LiftComplex R) := (source P N).total (up ℤ)
abbrev targetTotal (P : RightComplex R) (N : LiftComplex R) := (target P N).total (up ℤ)

def sourceMap {P Q : RightComplex R} {N N' : LiftComplex R}
    (f : P ⟶ Q) (g : N ⟶ N') : source P N ⟶ source Q N' :=
  let B := (SheafOfModules.RingedSite.Tensor.Relative.curried.{u, v, w, max w z} R).mapBifunctorHomologicalComplex
    (up ℤ) (up ℤ)
  (B.map f).app _ ≫ (B.obj Q).map
    (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.mapHomologicalComplex
      (up ℤ)).map g)

def targetMap {P Q : RightComplex R} {N N' : LiftComplex R}
    (f : P ⟶ Q) (g : N ⟶ N') : target P N ⟶ target Q N' :=
  let B := (SheafOfModules.RingedSite.Tensor.Relative.curried.{u, v, max w z, max w z}
    (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)
  (B.map (((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
      R).functor.mapHomologicalComplex (up ℤ)).map f)).app _ ≫
    (B.obj (((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
      R).functor.mapHomologicalComplex (up ℤ)).obj Q)).map g

private theorem sheafTensorMap_comp
    {M M' : RightModule.{u, v, w, max w z} R}
    {N N' : LeftModule.{u, v, w, max w z} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj f.val (𝟙 N.val)) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj (𝟙 M'.val) g.val) =
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
      (Tensor.Relative.presheafMap R.obj f.val g.val) := by
  rw [← Functor.map_comp, ← Tensor.Relative.presheafMap_comp]
  simp

private theorem sheafTensorMap_comp_lift
    {M M' : RightModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {N N' : LeftModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val (𝟙 N.val)) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj (𝟙 M'.val) g.val) =
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
      (Tensor.Relative.presheafMap
        (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val g.val) := by
  rw [← Functor.map_comp, ← Tensor.Relative.presheafMap_comp]
  simp

private theorem sheafTensorMap_comp_pre
    {M M' : RightModule.{u, v, w, max w z} R}
    {N N' : LeftModule.{u, v, w, max w z} R}
    {X : Sheaf J AddCommGrpCat.{max w z}}
    (h : SheafOfModules.RingedSite.Tensor.Relative.sheaf R M' N' ⟶ X) (f : M ⟶ M')
    (g : N ⟶ N') :
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj f.val (𝟙 N.val)) ≫
      ((presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj (𝟙 M'.val) g.val) ≫ h) =
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj f.val g.val) ≫ h := by
  rw [← Category.assoc, sheafTensorMap_comp f g]

private theorem sheafTensorMap_comp_pre_assoc
    {M M' : RightModule.{u, v, w, max w z} R}
    {N N' : LeftModule.{u, v, w, max w z} R}
    {X : Sheaf J AddCommGrpCat.{max w z}}
    (h : SheafOfModules.RingedSite.Tensor.Relative.sheaf R M' N' ⟶ X) (f : M ⟶ M')
    (g : N ⟶ N') :
    ((presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj f.val (𝟙 N.val)) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj (𝟙 M'.val) g.val)) ≫ h =
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj f.val g.val) ≫ h := by
  rw [sheafTensorMap_comp f g]

private theorem sheafTensorMap_comp_lift_pre
    {M M' : RightModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {N N' : LeftModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {X : Sheaf J AddCommGrpCat.{max w z}}
    (h : SheafOfModules.RingedSite.Tensor.Relative.sheaf
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) M' N' ⟶ X)
    (f : M ⟶ M') (g : N ⟶ N') :
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val (𝟙 N.val)) ≫
      ((presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj (𝟙 M'.val) g.val) ≫ h) =
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val g.val) ≫ h := by
  rw [← Category.assoc, sheafTensorMap_comp_lift f g]

private theorem sheafTensorMap_comp_lift_pre_assoc
    {M M' : RightModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {N N' : LeftModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {X : Sheaf J AddCommGrpCat.{max w z}}
    (h : SheafOfModules.RingedSite.Tensor.Relative.sheaf
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) M' N' ⟶ X)
    (f : M ⟶ M') (g : N ⟶ N') :
    ((presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val (𝟙 N.val)) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj (𝟙 M'.val) g.val)) ≫ h =
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val g.val) ≫ h := by
  rw [sheafTensorMap_comp_lift f g]

private theorem sheafTensorMap_comp_lift_post
    {M M' : RightModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {N N' : LeftModule.{u, v, max w z, max w z}
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)}
    {X : Sheaf J AddCommGrpCat.{max w z}}
    (h : X ⟶ SheafOfModules.RingedSite.Tensor.Relative.sheaf
      (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) M N)
    (f : M ⟶ M') (g : N ⟶ N') :
    (h ≫ (presheafToSheaf J AddCommGrpCat.{max w z}).map
      (Tensor.Relative.presheafMap
        (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val (𝟙 N.val))) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj (𝟙 M'.val) g.val) =
    h ≫ (presheafToSheaf J AddCommGrpCat.{max w z}).map
      (Tensor.Relative.presheafMap
        (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj f.val g.val) := by
  rw [Category.assoc, sheafTensorMap_comp_lift]

@[simp]
theorem bicomplexIso_hom_component (P : RightComplex R) (N : LiftComplex R) (p q : ℤ) :
    ((bicomplexIso P N).hom.f p).f q =
      (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
        (P.X p) (N.X q)).hom := rfl

@[simp]
theorem bicomplexIso_inv_component (P : RightComplex R) (N : LiftComplex R) (p q : ℤ) :
    ((bicomplexIso P N).inv.f p).f q =
      (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
        (P.X p) (N.X q)).inv := rfl


theorem bicomplexIso_hom_naturality {P Q : RightComplex R} {N N' : LiftComplex R}
    (f : P ⟶ Q) (g : N ⟶ N') :
    sourceMap f g ≫ (bicomplexIso Q N').hom =
      (bicomplexIso P N).hom ≫ targetMap f g := by
  ext p q : 2
  have hleft := sheafTensorMap_comp_pre_assoc
    (R := R) (M := P.X p) (M' := Q.X p)
    (N := (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj (N.X q))
    (N' := (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj (N'.X q))
    (h := (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
      (Q.X p) (N'.X q)).hom) (f := f.f p)
    (g := (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.map (g.f q))
  have hright := sheafTensorMap_comp_lift_post
    (R := R)
    (M := (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
      R).functor.obj (P.X p))
    (M' := (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
      R).functor.obj (Q.X p))
    (N := N.X q) (N' := N'.X q)
    (h := (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
      (P.X p) (N.X q)).hom)
    (f := (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
      R).functor.map (f.f p)) (g := g.f q)
  change
    ((presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj (f.f p).val
          (𝟙 ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj
            (N.X q)).val)) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap R.obj (𝟙 (Q.X p).val)
          ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.map
            (g.f q)).val)) ≫
      (RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
        (Q.X p) (N'.X q)).hom =
    ((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso R
        (P.X p) (N.X q)).hom ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj
          ((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
            R).functor.map (f.f p)).val (𝟙 (N.X q).val))) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (Tensor.Relative.presheafMap
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj
          (𝟙 ((RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.rightEquivalence.{u, v, w, z}
            R).functor.obj (Q.X p)).val) (g.f q).val)
  rw [hleft, hright]
  exact RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.tensorIso_naturality
    R (f.f p) (g.f q)

theorem bicomplexIso_inv_naturality {P Q : RightComplex R} {N N' : LiftComplex R}
    (f : P ⟶ Q) (g : N ⟶ N') :
    targetMap f g ≫ (bicomplexIso Q N').inv =
      (bicomplexIso P N).inv ≫ sourceMap f g := by
  apply (cancel_mono (bicomplexIso Q N').hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [bicomplexIso_hom_naturality]
  simp

noncomputable def totalHom (P : RightComplex R) (N : LiftComplex R) :
    sourceTotal P N ⟶ targetTotal P N :=
  HomologicalComplex₂.total.map (bicomplexIso P N).hom (up ℤ)

noncomputable def totalInv (P : RightComplex R) (N : LiftComplex R) :
    targetTotal P N ⟶ sourceTotal P N :=
  HomologicalComplex₂.total.map (bicomplexIso P N).inv (up ℤ)

noncomputable def totalIso (P : RightComplex R) (N : LiftComplex R) :
    sourceTotal P N ≅ targetTotal P N where
  hom := totalHom P N
  inv := totalInv P N
  hom_inv_id := by
    dsimp [totalHom, totalInv]
    rw [← HomologicalComplex₂.total.map_comp, (bicomplexIso P N).hom_inv_id,
      HomologicalComplex₂.total.map_id]
  inv_hom_id := by
    dsimp [totalHom, totalInv]
    rw [← HomologicalComplex₂.total.map_comp, (bicomplexIso P N).inv_hom_id,
      HomologicalComplex₂.total.map_id]

@[reassoc]
theorem totalIso_hom_ι (P : RightComplex R) (N : LiftComplex R)
    (p q n : ℤ) (h : p + q = n) :
    (source P N).ιTotal (up ℤ) p q n h ≫ (totalIso P N).hom.f n =
      ((bicomplexIso P N).hom.f p).f q ≫
        (target P N).ιTotal (up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map (source P N) (target P N) (bicomplexIso P N).hom
    (up ℤ) p q n h

@[reassoc]
theorem totalIso_inv_ι (P : RightComplex R) (N : LiftComplex R)
    (p q n : ℤ) (h : p + q = n) :
    (target P N).ιTotal (up ℤ) p q n h ≫ (totalIso P N).inv.f n =
      ((bicomplexIso P N).inv.f p).f q ≫
        (source P N).ιTotal (up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map (target P N) (source P N) (bicomplexIso P N).inv
    (up ℤ) p q n h

theorem totalIso_hom_d (P : RightComplex R) (N : LiftComplex R) (n n' : ℤ) :
    (totalIso P N).hom.f n ≫ (targetTotal P N).d n n' =
      (sourceTotal P N).d n n' ≫ (totalIso P N).hom.f n' :=
  (totalIso P N).hom.comm n n'

theorem totalIso_inv_d (P : RightComplex R) (N : LiftComplex R) (n n' : ℤ) :
    (totalIso P N).inv.f n ≫ (sourceTotal P N).d n n' =
      (targetTotal P N).d n n' ≫ (totalIso P N).inv.f n' :=
  (totalIso P N).inv.comm n n'

theorem augmentation_naturality {P Q : RightComplex R} {N N' : LiftComplex R}
    (εP : P ⟶ Q) (εN : N ⟶ N') :
    HomologicalComplex₂.total.map (sourceMap εP εN) (up ℤ) ≫ (totalIso Q N').hom =
      (totalIso P N).hom ≫ HomologicalComplex₂.total.map (targetMap εP εN) (up ℤ) := by
  simpa [totalIso, totalHom, ← HomologicalComplex₂.total.map_comp] using
    congrArg (fun f ↦ HomologicalComplex₂.total.map f (up ℤ))
      (bicomplexIso_hom_naturality εP εN)

theorem augmentation_naturality_ι {P Q : RightComplex R} {N N' : LiftComplex R}
    (εP : P ⟶ Q) (εN : N ⟶ N') (p q n : ℤ) (h : p + q = n) :
    (source P N).ιTotal (up ℤ) p q n h ≫
        (HomologicalComplex₂.total.map (sourceMap εP εN) (up ℤ) ≫
          (totalIso Q N').hom).f n =
      (source P N).ιTotal (up ℤ) p q n h ≫
        ((totalIso P N).hom ≫
          HomologicalComplex₂.total.map (targetMap εP εN) (up ℤ)).f n := by
  exact congrArg (fun k ↦ (source P N).ιTotal (up ℤ) p q n h ≫ k.f n)
    (augmentation_naturality εP εN)

theorem augmentation_inv_naturality {P Q : RightComplex R} {N N' : LiftComplex R}
    (εP : P ⟶ Q) (εN : N ⟶ N') :
    HomologicalComplex₂.total.map (targetMap εP εN) (up ℤ) ≫ (totalIso Q N').inv =
      (totalIso P N).inv ≫ HomologicalComplex₂.total.map (sourceMap εP εN) (up ℤ) := by
  apply (cancel_mono (totalIso Q N').hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [augmentation_naturality]
  simp

theorem augmentation_inv_naturality_ι {P Q : RightComplex R} {N N' : LiftComplex R}
    (εP : P ⟶ Q) (εN : N ⟶ N') (p q n : ℤ) (h : p + q = n) :
    (target P N).ιTotal (up ℤ) p q n h ≫
        (HomologicalComplex₂.total.map (targetMap εP εN) (up ℤ) ≫
          (totalIso Q N').inv).f n =
      (target P N).ιTotal (up ℤ) p q n h ≫
        ((totalIso P N).inv ≫
          HomologicalComplex₂.total.map (sourceMap εP εN) (up ℤ)).f n := by
  exact congrArg (fun k ↦ (target P N).ιTotal (up ℤ) p q n h ≫ k.f n)
    (augmentation_inv_naturality εP εN)

end
end
end RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor.MixedModel
