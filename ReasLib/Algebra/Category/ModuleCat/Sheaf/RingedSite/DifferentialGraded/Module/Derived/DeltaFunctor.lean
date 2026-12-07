module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone.Functoriality
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Limits
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Forget.Exact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The delta functor of differential graded module sheaves

For a short exact sequence of differential graded module sheaves, the projection from the
mapping cone of the first map to the third term is a quasi-isomorphism.  Inverting that map in
the intrinsic DG derived category gives the canonical connecting morphism.  This stays in the
single DG direction; it does not replace DG modules by cochain complexes of DG modules.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

namespace SheafOfModules.RingedSite.DifferentialGradedModule.DerivedCategory.Delta

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}} {A : DGA(O)}

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map from the mapping cone of the first arrow of a short complex to its third
object.  Degreewise, it is the first projection followed by the second arrow. -/
noncomputable def coneProjection (S : ShortComplex Mod(A, d)) :
    mappingCone S.f ⟶ S.X₃ where
  toCochainMap :=
    { f := fun n ↦
        eqToHom (mappingCone_X S.f n) ≫ biprod.fst ≫ S.g.toCochainMap.f n
      comm' := by
        intro i j hij
        change i + 1 = j at hij
        subst j
        change biprod.fst ≫ S.g.toCochainMap.f i ≫ S.X₃.toComplex.d i (i + 1) =
          (mappingCone S.f).toComplex.d i (i + 1) ≫
            biprod.fst ≫ S.g.toCochainMap.f (i + 1)
        rw [mappingCone_d_desc_lift]
        have hz : S.f.toCochainMap.f (i + 1) ≫ S.g.toCochainMap.f (i + 1) = 0 :=
          congrArg (fun k : S.X₁ ⟶ S.X₃ ↦ k.toCochainMap.f (i + 1)) S.zero
        apply biprod.hom_ext'
        · simpa only [Category.assoc, biprod.inl_desc_assoc, biprod.inl_fst_assoc,
            Category.id_comp] using S.g.toCochainMap.comm i (i + 1)
        · simpa only [Category.assoc, biprod.inr_fst_assoc, zero_comp,
            biprod.inr_desc_assoc, biprod.lift_fst_assoc] using hz.symm }
  comm := by
    intro n m
    change mappingConeSmul n m ≫ biprod.fst ≫ S.g.toCochainMap.f (n + m) =
      ((biprod.fst ≫ S.g.toCochainMap.f n) ▷ A.toComplex.X m) ≫ S.X₃.smul n m
    dsimp only [mappingConeSmul, mappingConeTerm]
    simp only [Category.assoc, biprod.map_fst_assoc, Functor.mapBiprod_hom,
      biprod.lift_fst_assoc]
    change (biprod.fst ▷ A.toComplex.X m) ≫ S.X₂.smul n m ≫
        S.g.toCochainMap.f (n + m) =
      ((biprod.fst ≫ S.g.toCochainMap.f n) ▷ A.toComplex.X m) ≫ S.X₃.smul n m
    rw [S.g.comm]
    simp only [Category.assoc, comp_whiskerRight]

/-- The degreewise map of `coneProjection` is the first biproduct projection followed by the
second arrow of the short complex. -/
@[simp]
theorem coneProjection_f (S : ShortComplex Mod(A, d)) (n : ℤ) :
    (coneProjection S).toCochainMap.f n =
      eqToHom (mappingCone_X S.f n) ≫ biprod.fst ≫ S.g.toCochainMap.f n := rfl

/-- The mapping-cone inclusion followed by the cone projection is the second arrow of the short
complex. -/
@[reassoc]
theorem inr_coneProjection (S : ShortComplex Mod(A, d)) :
    MappingCone.inr S.f ≫ coneProjection S = S.g := by
  apply hom_ext
  intro n
  change biprod.inl ≫ (biprod.fst ≫ S.g.toCochainMap.f n) = S.g.toCochainMap.f n
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Cone projection is natural in morphisms of short complexes. -/
theorem coneProjection_naturality
    {S T : ShortComplex Mod(A, d)} (f : S ⟶ T) :
    MappingCone.map (f := S.f) (g := T.f) (a := f.τ₁) (b := f.τ₂)
        (CommSq.mk f.comm₁₂.symm) ≫ coneProjection T =
      coneProjection S ≫ f.τ₃ := by
  apply hom_ext
  intro n
  change biprod.map (f.τ₂.toCochainMap.f n) (f.τ₁.toCochainMap.f (n + 1)) ≫
      (biprod.fst ≫ T.g.toCochainMap.f n) =
    (biprod.fst ≫ S.g.toCochainMap.f n) ≫ f.τ₃.toCochainMap.f n
  have h := congrArg (fun k : S.X₂ ⟶ T.X₃ ↦ k.toCochainMap.f n) f.comm₂₃
  change f.τ₂.toCochainMap.f n ≫ T.g.toCochainMap.f n =
    S.g.toCochainMap.f n ≫ f.τ₃.toCochainMap.f n at h
  simpa only [Category.assoc, biprod.map_fst_assoc] using congrArg (biprod.fst ≫ ·) h

set_option backward.isDefEq.respectTransparency false in
/-- For a short exact sequence, the cone projection is a quasi-isomorphism of differential
graded module sheaves. -/
theorem coneProjection_quasiIso (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    Module.quasiIso A (coneProjection S) := by
  let U := S.map (forgetToComplex A)
  have hU : U.ShortExact := shortExact_forgetToComplex A S hS
  letI := CochainComplex.mappingCone.quasiIso_descShortComplex hU
  have heq : (coneProjection S).toCochainMap =
      (mappingConeToCochainMappingCone S.f).hom ≫
        CochainComplex.mappingCone.descShortComplex U := by
    apply HomologicalComplex.hom_ext
    intro n
    change biprod.fst ≫ S.g.toCochainMap.f n =
      (cochainMappingConeXIso S.f n).inv ≫
        (CochainComplex.mappingCone.descShortComplex U).f n
    dsimp only [CochainComplex.mappingCone.descShortComplex]
    rw [CochainComplex.mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
    simp only [CochainComplex.HomComplex.Cochain.zero_v, comp_zero, zero_add]
    change biprod.fst ≫ S.g.toCochainMap.f n =
      (cochainMappingConeXIso S.f n).inv ≫
        (HomologicalComplex.homotopyCofiber.sndX S.f.toCochainMap n ≫
          S.g.toCochainMap.f n)
    apply biprod.hom_ext' <;>
      simp [cochainMappingConeXIso, Category.assoc, ← biprod.braiding'_eq_braiding]
  change _root_.QuasiIso (coneProjection S).toCochainMap
  rw [heq]
  exact quasiIso_comp _ _

/-- The canonical isomorphism from the mapping cone to the third term after DG localization. -/
noncomputable def coneIso (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    (Q A).obj (mappingCone S.f) ≅ (Q A).obj S.X₃ :=
  Localization.isoOfHom (Q A) (Module.quasiIso A) (coneProjection S)
    (coneProjection_quasiIso S hS)

/-- The forward map of `coneIso` is the localized cone projection. -/
@[simp]
theorem coneIso_hom (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    (coneIso S hS).hom = (Q A).map (coneProjection S) := by
  simp [coneIso]

/-- Lemma 24.27.1 (0FTB): the connecting morphism is the inverse cone comparison followed by
the mapping-cone projection to the shift of the first term. -/
@[stacks 0FTB "connecting morphism for DG module sheaves"]
noncomputable def δ (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    (Q A).obj S.X₃ ⟶ ((Q A).obj S.X₁)⟦(1 : ℤ)⟧ :=
  (coneIso S hS).inv ≫
    (Q A).map (MappingCone.toShift S.f) ≫
      ((Q A).commShiftIso (1 : ℤ)).hom.app S.X₁

/-- Precomposing the connecting morphism with the cone comparison recovers the localized third
map of the mapping-cone triangle. -/
@[reassoc]
theorem coneIso_hom_δ (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    (coneIso S hS).hom ≫ δ S hS =
      (Q A).map (MappingCone.toShift S.f) ≫
        ((Q A).commShiftIso (1 : ℤ)).hom.app S.X₁ := by
  dsimp [δ]
  simp only [Iso.hom_inv_id_assoc]
  rfl

/-- The canonical triangle attached to a short exact sequence of DG module sheaves. -/
noncomputable def triangle (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    Triangle (DerivedCategory A) :=
  Triangle.mk ((Q A).map S.f) ((Q A).map S.g) (δ S hS)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical triangle of a short exact sequence of DG module sheaves is distinguished. -/
theorem triangle_distinguished (S : ShortComplex Mod(A, d)) (hS : S.ShortExact) :
    triangle S hS ∈ distTriang (DerivedCategory A) := by
  have hcone : (Q A).mapTriangle.obj (MappingCone.triangle S.f) ∈
      distTriang (DerivedCategory A) := by
    apply isomorphic_distinguished _
      ((Qh A).map_distinguished _ (Homotopy.mappingCone_triangleK_distinguished A S.f))
    exact ((Functor.mapTriangleCompIso (toK A) (Qh A)).app
      (MappingCone.triangle S.f))
  apply isomorphic_distinguished _ hcone _
  refine (Triangle.isoMk ((Q A).mapTriangle.obj (MappingCone.triangle S.f))
    (triangle S hS) (Iso.refl _) (Iso.refl _) (coneIso S hS)
    ?_ ?_ ?_).symm
  · change (Q A).map S.f ≫ 𝟙 _ = 𝟙 _ ≫ (Q A).map S.f
    simp only [Category.comp_id, Category.id_comp]
  · change (Q A).map (MappingCone.inr S.f) ≫ (coneIso S hS).hom =
      𝟙 _ ≫ (Q A).map S.g
    simp only [coneIso_hom, ← Functor.map_comp, inr_coneProjection, Category.id_comp]
  · dsimp only [Functor.mapTriangle, MappingCone.triangle, triangle, Triangle.mk,
      Iso.refl_hom]
    simp only [Iso.refl_hom, coneIso_hom_δ]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Connecting morphisms are natural in maps of short exact sequences. -/
theorem δ_naturality {S T : ShortComplex Mod(A, d)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    CommSq ((Q A).map f.τ₃) (δ S hS) (δ T hT)
      (((Q A).map f.τ₁)⟦(1 : ℤ)⟧') := by
  refine ⟨?_⟩
  apply (cancel_epi (coneIso S hS).hom).mp
  let c := MappingCone.map (CommSq.mk f.comm₁₂.symm)
  have hc : (Q A).map c ≫ (coneIso T hT).hom =
      (coneIso S hS).hom ≫ (Q A).map f.τ₃ := by
    simp only [coneIso_hom, ← Functor.map_comp]
    exact congrArg ((Q A).map) (coneProjection_naturality f)
  calc
    (coneIso S hS).hom ≫ (Q A).map f.τ₃ ≫ δ T hT =
        (Q A).map c ≫ (coneIso T hT).hom ≫ δ T hT := by
      rw [← Category.assoc, ← hc, Category.assoc]
    _ = (Q A).map c ≫ (Q A).map (MappingCone.toShift T.f) ≫
        ((Q A).commShiftIso (1 : ℤ)).hom.app T.X₁ := by rw [coneIso_hom_δ]
    _ = (Q A).map (MappingCone.toShift S.f) ≫ (Q A).map (f.τ₁⟦(1 : ℤ)⟧') ≫
        ((Q A).commShiftIso (1 : ℤ)).hom.app T.X₁ := by
      rw [← Functor.map_comp_assoc, ← MappingCone.toShift_map_shift, Functor.map_comp_assoc]
    _ = (coneIso S hS).hom ≫ δ S hS ≫ ((Q A).map f.τ₁)⟦(1 : ℤ)⟧' := by
      rw [Functor.commShiftIso_hom_naturality]
      simp only [← Category.assoc, coneIso_hom_δ]

/-- Lemma 24.27.1 (0FTB): localization from DG module sheaves to their intrinsic derived
category, equipped with its mapping-cone connecting morphisms. -/
@[stacks 0FTB "delta functor from DG module sheaves to the intrinsic derived category"]
noncomputable def functor (A : DGA(O)) : DeltaFunctor Mod(A, d) (DerivedCategory A) where
  toFunctor := Q A
  additive := qAdditive A
  δ := fun {S} hS ↦ δ S hS
  map_distinguished := fun {S} hS ↦ triangle_distinguished S hS
  δ_naturality := fun {_ _} hS hT f ↦ δ_naturality hS hT f

/-- The underlying localization functor of the canonical DG delta functor preserves arbitrary
coproducts. -/
instance functor_preservesCoproducts (A : DGA(O)) (ι : Type*) :
    PreservesColimitsOfShape (Discrete ι) (functor A).toFunctor :=
  DerivedCategory.Coproduct.qPreserves A ι

/-- The underlying functor of the canonical DG delta functor is localization. -/
@[simp]
theorem functor_toFunctor (A : DGA(O)) :
    (functor A).toFunctor = Q A := rfl

/-- The boundary stored by the canonical DG delta functor is `Delta.δ`. -/
@[simp]
theorem functor_δ (A : DGA(O)) {S : ShortComplex Mod(A, d)} (hS : S.ShortExact) :
    (functor A).δ (S := S) hS = δ S hS := rfl

end SheafOfModules.RingedSite.DifferentialGradedModule.DerivedCategory.Delta
