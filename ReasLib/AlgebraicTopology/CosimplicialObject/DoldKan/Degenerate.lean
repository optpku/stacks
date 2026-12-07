module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Projection
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Degenerate cochain complexes of cosimplicial objects

The existing degenerate cochain complex is obtained by applying the simplicial degenerate-complex
construction in the opposite category. This leaf also owns the independent first-coface source
presentation and its image inclusion, used by the source normalized quotient.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan
open Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]
/-! The following source map is independent of the transported degenerate owner below.
Its image is the sum of the first coface images in positive degree. -/

namespace sourceDegenerateCochains

set_option backward.isDefEq.respectTransparency false

/-- The coface as a map of the underlying functor. -/
def coface (U : SimplexCategory ⥤ A) {n : ℕ} (i : Fin (n + 2)) :
    U.obj ⦋n⦌ ⟶ U.obj ⦋n + 1⦌ := U.map (SimplexCategory.δ i)

@[simp] theorem coface_eq_δ (U : SimplexCategory ⥤ A) {n : ℕ} (i : Fin (n + 2)) :
    coface U i = CosimplicialObject.δ U i := rfl

@[reassoc]
theorem coface_comp_coface (U : SimplexCategory ⥤ A) {n : ℕ}
    {i j : Fin (n + 2)} (h : i ≤ j) :
    coface U i ≫ coface U j.succ = coface U j ≫ coface U i.castSucc := by
  simpa only [coface, CosimplicialObject.δ] using (CosimplicialObject.δ_comp_δ U h)

@[reassoc]
theorem coface_comp_coface_self (U : SimplexCategory ⥤ A) {n : ℕ} (i : Fin (n + 2)) :
    coface U i ≫ coface U i.castSucc = coface U i ≫ coface U i.succ := by
  simpa only [coface, CosimplicialObject.δ] using (CosimplicialObject.δ_comp_δ_self U (i := i))

@[reassoc]
theorem coface_naturality {U V : SimplexCategory ⥤ A} (f : U ⟶ V)
    {n : ℕ} (i : Fin (n + 2)) :
    coface U i ≫ f.app ⦋n + 1⦌ = f.app ⦋n⦌ ≫ coface V i := f.naturality _

variable [HasFiniteCoproducts A]

/-- The source presentation of degenerate cochains in degree `n + 1`.
The last coface is deliberately omitted. -/
def cofaceMap (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    (∐ fun _ : Fin (n + 1) => U.obj ⦋n⦌) ⟶ U.obj ⦋n + 1⦌ :=
  Sigma.desc (fun i => coface U i.castSucc)

/-- Each summand maps by its designated coface. -/
@[reassoc]
theorem ι_cofaceMap (U : (SimplexCategory ⥤ A)) (n : ℕ) (i : Fin (n + 1)) :
    Sigma.ι (fun _ : Fin (n + 1) => U.obj ⦋n⦌) i ≫ cofaceMap U n =
      coface U i.castSucc := Sigma.ι_desc _ _

/-- The actual source inclusion: the sum of the first coface images. -/
def inclusion [HasImages A] (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    image (cofaceMap U n) ⟶ U.obj ⦋n + 1⦌ :=
  image.ι (cofaceMap U n)

end sourceDegenerateCochains

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]

/-- The functor assigning the transported degenerate cochain complex to a cosimplicial object. -/
@[stacks 019I "degenerate cochain complex functor"]
abbrev degenerateCochainComplex.functor : CosimplicialObject A ⥤ CochainComplex A ℕ :=
  ((CategoryTheory.cosimplicialSimplicialEquiv A).functor ⋙
      AlgebraicTopology.DoldKan.degenerateComplex.functor).rightOp ⋙
    HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

/-- The degenerate cochain complex of a cosimplicial object. -/
@[stacks 019I "degenerate cochain complex"]
abbrev degenerateCochainComplex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  degenerateCochainComplex.functor.obj U

namespace degenerateCochainComplex

namespace opposite

/-- The canonical inclusion into the opposite-simplicial model of the alternating coface
complex. -/
@[stacks 019I "degenerate cochain inclusion in the opposite model"]
def ι (U : CosimplicialObject A) :
    degenerateCochainComplex U ⟶ DoldKan.alternatingCoface.opposite.complex.obj U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((degenerateComplex.π U.op).op)

/-- The canonical projection from the opposite-simplicial model of the alternating coface
complex onto degenerate cochains. -/
@[stacks 019I "degenerate cochain projection in the opposite model"]
def ρ (U : CosimplicialObject A) :
    DoldKan.alternatingCoface.opposite.complex.obj U ⟶ degenerateCochainComplex U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((degenerateComplex.ι U.op).op)

end opposite

/-- The degree-`n` object is the unopposite of the degree-`n` degenerate subobject of `U.op`. -/
@[simp, stacks 019I "degenerate cochain complex object formula"]
theorem obj_X (U : CosimplicialObject A) (n : ℕ) :
    (degenerateCochainComplex U).X n =
      Opposite.unop (degenerateSubobject U.op n : Aᵒᵖ) := by rfl

/-- The differential from degree `n` to degree `n + 1` is the unopposite degenerate
differential. -/
@[stacks 019I "degenerate cochain complex differential formula"]
theorem obj_d (U : CosimplicialObject A) (n : ℕ) :
    (degenerateCochainComplex U).d n (n + 1) =
      (degenerateComplex.d U.op n).unop := by
  change ((degenerateComplex U.op).d (n + 1) n).unop = _
  rw [degenerateComplex.obj_d]
  rfl

/-- The canonical inclusion of the degenerate cochain complex into the alternating coface
complex. -/
@[stacks 019I "degenerate cochain inclusion"]
def ι (U : CosimplicialObject A) :
    degenerateCochainComplex U ⟶ (alternatingCofaceMapComplex A).obj U :=
  opposite.ι U ≫ (DoldKan.alternatingCoface.opposite.appIso U).inv

/-- The degree-`n` component of the degenerate cochain inclusion is the unopposite simplicial
degenerate projection. -/
@[simp, stacks 019I "degenerate cochain inclusion component"]
theorem ι.f (U : CosimplicialObject A) (n : ℕ) :
    (ι U).f n = ((degenerateComplex.π U.op).f n).unop := by
  change ((degenerateComplex.π U.op).f n).unop ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- Naturality of the inclusion of degenerate cochain complexes. -/
@[reassoc, stacks 019I "degenerate cochain inclusion naturality"]
theorem ι.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    degenerateCochainComplex.functor.map f ≫ ι V =
      ι U ≫ (alternatingCofaceMapComplex A).map f := by
  have h : degenerateCochainComplex.functor.map f ≫ opposite.ι V =
      opposite.ι U ≫ DoldKan.alternatingCoface.opposite.complex.map f := by
    let g := (cosimplicialSimplicialEquiv A).functor.map f.op
    have hp := degenerateComplex.π.naturality g
    change AlternatingFaceMapComplex.map g ≫
          degenerateComplex.π ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U)) =
        degenerateComplex.π ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V)) ≫
          degenerateComplex.map g at hp
    have hp' := congrArg Quiver.Hom.op hp.symm
    let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
    change
      F.map (degenerateComplex.map g).op ≫
          F.map (degenerateComplex.π
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V))).op =
        F.map (degenerateComplex.π
          ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U))).op ≫
          F.map (AlternatingFaceMapComplex.map g).op
    have hp'' := hp'
    simp only [op_comp] at hp''
    simpa only [F.map_comp] using congrArg (fun k => F.map k) hp''
  have h_inv : DoldKan.alternatingCoface.opposite.complex.map f ≫
      (DoldKan.alternatingCoface.opposite.appIso V).inv =
      (DoldKan.alternatingCoface.opposite.appIso U).inv ≫
        (alternatingCofaceMapComplex A).map f := by
    apply (cancel_mono (DoldKan.alternatingCoface.opposite.appIso V).hom).1
    simp only [Category.assoc]
    rw [DoldKan.alternatingCoface.opposite.appIso.naturality]
    simp
  simp only [ι]
  rw [← Category.assoc, h, Category.assoc, h_inv]
  simp only [Category.assoc]

/-- The canonical inclusions of degenerate cochain complexes form a natural transformation
`D ⟶ s`. -/
@[stacks 019I "degenerate subcomplex inclusion"]
def ι.natTrans : degenerateCochainComplex.functor ⟶ alternatingCofaceMapComplex A where
  app U := ι U
  naturality _ _ f := ι.naturality f

/-- The inclusion natural transformation has component `ι U` at `U`. -/
@[simp, stacks 019I "degenerate cochain inclusion natural transformation component"]
theorem ι.natTrans.app (U : CosimplicialObject A) :
    (ι.natTrans (A := A)).app U = ι U := rfl

/-- The canonical projection from the alternating coface complex onto degenerate cochains. -/
@[stacks 019I "degenerate cochain projection"]
def ρ (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ degenerateCochainComplex U :=
  (DoldKan.alternatingCoface.opposite.appIso U).hom ≫ opposite.ρ U

/-- The degree-`n` component of the degenerate cochain projection is the unopposite simplicial
degenerate inclusion. -/
@[simp, stacks 019I "degenerate cochain projection component"]
theorem ρ.f (U : CosimplicialObject A) (n : ℕ) :
    (ρ U).f n = ((degenerateComplex.ι U.op).f n).unop := by
  change 𝟙 _ ≫ ((degenerateComplex.ι U.op).f n).unop = _
  simp only [Category.id_comp]

/-- Naturality of the canonical projection onto degenerate cochains. -/
@[reassoc, stacks 019I "degenerate cochain projection naturality"]
theorem ρ.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ ρ V =
      ρ U ≫ degenerateCochainComplex.functor.map f := by
  have h : DoldKan.alternatingCoface.opposite.complex.map f ≫ opposite.ρ V =
      opposite.ρ U ≫ degenerateCochainComplex.functor.map f := by
    let g := (cosimplicialSimplicialEquiv A).functor.map f.op
    have hi := degenerateComplex.ι.naturality g
    change degenerateComplex.map g ≫
          degenerateComplex.ι ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U)) =
        degenerateComplex.ι ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V)) ≫
          AlternatingFaceMapComplex.map g at hi
    have hi' := congrArg Quiver.Hom.op hi.symm
    let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
    change
      F.map (AlternatingFaceMapComplex.map g).op ≫
          F.map (degenerateComplex.ι
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V))).op =
        F.map (degenerateComplex.ι
          ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U))).op ≫
          F.map (degenerateComplex.map g).op
    have hi'' := hi'
    simp only [op_comp] at hi''
    simpa only [F.map_comp] using congrArg (fun k => F.map k) hi''
  have h_hom : (DoldKan.alternatingCoface.opposite.appIso U).hom ≫
      DoldKan.alternatingCoface.opposite.complex.map f =
      (alternatingCofaceMapComplex A).map f ≫
        (DoldKan.alternatingCoface.opposite.appIso V).hom := by
    exact (DoldKan.alternatingCoface.opposite.appIso.naturality f).symm
  simp only [ρ]
  simp only [Category.assoc]
  rw [← Category.assoc, ← h_hom, Category.assoc, h]

/-- The canonical projections onto degenerate cochains form a natural transformation `s ⟶ D`. -/
@[stacks 019I "degenerate cochain projection natural transformation"]
def ρ.natTrans : alternatingCofaceMapComplex A ⟶ degenerateCochainComplex.functor where
  app U := ρ U
  naturality _ _ f := ρ.naturality f

/-- The projection natural transformation has component `ρ U` at `U`. -/
@[simp, stacks 019I "degenerate cochain projection natural transformation component"]
theorem ρ.natTrans.app (U : CosimplicialObject A) :
    (ρ.natTrans (A := A)).app U = ρ U := rfl

/-- The degenerate cochain inclusion is a section of the degenerate projection. -/
@[reassoc, stacks 019I "degenerate cochain inclusion-projection retraction"]
theorem ι_comp_ρ (U : CosimplicialObject A) :
    ι U ≫ ρ U = 𝟙 (degenerateCochainComplex U) := by
  simp only [ι, ρ, Category.assoc, Iso.inv_hom_id_assoc]
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  change F.map ((degenerateComplex.π U.op).op) ≫
      F.map ((degenerateComplex.ι U.op).op) = 𝟙 _
  rw [← F.map_comp]
  have hcomp : (degenerateComplex.π U.op).op ≫
      (degenerateComplex.ι U.op).op =
      (degenerateComplex.ι U.op ≫ degenerateComplex.π U.op).op := by
    simp only [op_comp]
  have hs := degenerateComplex.ι_comp_π U.op
  rw [hcomp]
  rw [congrArg Quiver.Hom.op hs]
  change F.map (𝟙 _) = 𝟙 _
  rw [F.map_id]

/-- A source-facing degenerate inclusion component, equipped with its canonical retraction. -/
@[stacks 019I "degenerate cochain component split monomorphism"]
def ι.appSplitMono (U : CosimplicialObject A) : SplitMono (ι U) where
  retraction := ρ U
  id := ι_comp_ρ U

/-- Every source-facing degenerate inclusion component is canonically split. -/
@[instance, stacks 019I "degenerate cochain component split monomorphism instance"]
theorem ι.appIsSplitMono (U : CosimplicialObject A) : IsSplitMono (ι U) :=
  ⟨⟨ι.appSplitMono U⟩⟩

/-- A source-facing degenerate projection component, equipped with its canonical section. -/
@[stacks 019I "degenerate cochain component split epimorphism"]
def ρ.appSplitEpi (U : CosimplicialObject A) : SplitEpi (ρ U) where
  section_ := ι U
  id := ι_comp_ρ U

/-- Every source-facing degenerate projection component is canonically split. -/
@[instance, stacks 019I "degenerate cochain component split epimorphism instance"]
theorem ρ.appIsSplitEpi (U : CosimplicialObject A) : IsSplitEpi (ρ U) :=
  ⟨⟨ρ.appSplitEpi U⟩⟩

/-- The source-facing inclusion and projection form a natural retract. -/
@[reassoc, stacks 019I "degenerate cochain natural retract law"]
theorem ι.natTrans_comp_ρ :
    ι.natTrans (A := A) ≫ ρ.natTrans (A := A) =
      𝟙 (degenerateCochainComplex.functor (A := A)) := by
  apply NatTrans.ext
  funext U
  exact ι_comp_ρ U

namespace ι

/-- The natural source-facing degenerate inclusion, equipped with its retraction. -/
@[stacks 019I "degenerate cochain natural split monomorphism"]
def splitMono : SplitMono (natTrans (A := A)) where
  retraction := ρ.natTrans (A := A)
  id := degenerateCochainComplex.ι.natTrans_comp_ρ (A := A)

/-- The natural source-facing degenerate inclusion is canonically split. -/
@[instance, stacks 019I "degenerate cochain natural split monomorphism instance"]
theorem isSplitMono : IsSplitMono (natTrans (A := A)) :=
  ⟨⟨splitMono⟩⟩

end ι

namespace ρ

/-- The natural source-facing degenerate projection, equipped with its section. -/
@[stacks 019I "degenerate cochain natural split epimorphism"]
def splitEpi : SplitEpi (natTrans (A := A)) where
  section_ := ι.natTrans (A := A)
  id := degenerateCochainComplex.ι.natTrans_comp_ρ (A := A)

/-- The natural source-facing degenerate projection is canonically split. -/
@[instance, stacks 019I "degenerate cochain natural split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (natTrans (A := A)) :=
  ⟨⟨splitEpi⟩⟩

end ρ

end degenerateCochainComplex

end CategoryTheory.CosimplicialObject

/-! Independent image-inclusion quotient API; existing live owners are preserved. -/
namespace CategoryTheory.CosimplicialObject.DoldKan.sourceDegenerate

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasFiniteCoproducts A] [HasImages A]

/-- The source presentation in positive degree: the first `n + 1` cofaces into degree `n + 1`.
The final coface is deliberately excluded. -/
def presentation (U : CosimplicialObject A) (n : ℕ) :
    (∐ fun _ : Fin (n + 1) => U.obj ⦋n⦌) ⟶ U.obj ⦋n + 1⦌ :=
  Sigma.desc (fun i => U.δ i.castSucc)

/-- The actual subobject spanned by the first cofaces in positive degree. -/
abbrev obj (U : CosimplicialObject A) (n : ℕ) : A := image (presentation U n)

/-- The inclusion of the first-coface image; this is independent of the transported owner. -/
def ι (U : CosimplicialObject A) (n : ℕ) : obj U n ⟶ U.obj ⦋n + 1⦌ :=
  image.ι (presentation U n)

instance (U : CosimplicialObject A) (n : ℕ) : Mono (ι U n) := by
  dsimp [ι]
  infer_instance

/-- Each of the first cofaces factors through the source inclusion. -/
def coface (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    U.obj ⦋n⦌ ⟶ obj U n :=
  Sigma.ι (fun _ : Fin (n + 1) => U.obj ⦋n⦌) i ≫ factorThruImage (presentation U n)

omit [Preadditive A] in
@[reassoc (attr := simp)]
theorem coface_ι (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    coface U n i ≫ ι U n = U.δ i.castSucc := by
  dsimp [coface, ι]
  rw [Category.assoc, image.fac, presentation, Sigma.ι_desc]

/-- Vanishing on the source image is precisely vanishing on all the first cofaces. -/
theorem ι_comp_eq_zero_iff [HasEqualizers A] (U : CosimplicialObject A) (n : ℕ)
    {T : A} (f : U.obj ⦋n + 1⦌ ⟶ T) :
    ι U n ≫ f = 0 ↔ ∀ i : Fin (n + 1), U.δ i.castSucc ≫ f = 0 := by
  constructor
  · intro h i
    rw [← coface_ι U n i, Category.assoc, h, comp_zero]
  · intro h
    apply (cancel_epi (factorThruImage (presentation U n))).1
    rw [comp_zero, ← Category.assoc, ι, image.fac]
    apply Sigma.hom_ext
    intro i
    simpa only [presentation, Sigma.ι_desc_assoc, comp_zero] using h i

end CategoryTheory.CosimplicialObject.DoldKan.sourceDegenerate
