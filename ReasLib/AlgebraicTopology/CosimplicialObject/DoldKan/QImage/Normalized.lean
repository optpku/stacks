module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Degenerate
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source normalized cochains and the transported image quotient

The default API uses the actual first-coface image quotient. The historical `QInfty`
cokernel and all of its original split data remain explicitly under `transported`.

@stack 019I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hI : HasImages (ChainComplex Aᵒᵖ ℕ)] [hC : HasCokernels (CochainComplex A ℕ)]

include hI hC

/-- The transported QInfty quotient associated to a cosimplicial object. -/
@[stacks 019I "canonical normalized cochain image quotient"]
noncomputable def obj (U : CosimplicialObject A) : CochainComplex A ℕ :=
  cokernel (degenerate.ι U)

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

/-- The canonical normalized cochain functor, defined as the cokernel of the image inclusion. -/
@[stacks 019I "canonical normalized cochain image quotient functor"]
noncomputable def functor : CosimplicialObject A ⥤ CochainComplex A ℕ :=
  (degenerate.ι.natTrans (A := A)).arrowFunctor ⋙ Limits.coker (CochainComplex A ℕ)

/-- The functorial quotient object agrees with the assumption-minimal object owner. -/
@[simp, stacks 019I "canonical normalized cochain functor object formula"]
theorem functor_obj (U : CosimplicialObject A) :
    (functor (A := A)).obj U = obj U := rfl

end Functorial

/-- The quotient map from alternating cochains to the canonical normalized image quotient. -/
@[stacks 019I "canonical normalized cochain image quotient map"]
noncomputable def π (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ obj U :=
  cokernel.π (degenerate.ι U)

/-- The canonical normalized image quotient map is an epimorphism. -/
@[instance, stacks 019I "canonical normalized quotient epimorphism"]
theorem π_epi (U : CosimplicialObject A) : Epi (π U) := by
  change Epi (cokernel.π (degenerate.ι U))
  infer_instance

/-- The canonical normalized quotient annihilates the degenerate image. -/
@[reassoc, stacks 019I "canonical normalized quotient annihilates image"]
theorem degenerate_ι_comp_π (U : CosimplicialObject A) :
    degenerate.ι U ≫ π U = 0 := by
  exact cokernel.condition (degenerate.ι U)

/-- Descend a cochain map through the canonical normalized image quotient. -/
@[stacks 019I "canonical normalized quotient descent"]
noncomputable def desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : degenerate.ι U ≫ f = 0) : obj U ⟶ K :=
  cokernel.desc (degenerate.ι U) f h

/-- The canonical normalized quotient descent formula. -/
@[reassoc, stacks 019I "canonical normalized quotient descent formula"]
theorem π_desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : degenerate.ι U ≫ f = 0) :
    π U ≫ desc U f h = f := by
  exact cokernel.π_desc (degenerate.ι U) f h

/-- Morphisms out of the canonical normalized quotient are determined after precomposition. -/
@[ext, stacks 019I "canonical normalized quotient hom extensionality"]
theorem hom_ext (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    {f g : obj U ⟶ K} (h : π U ≫ f = π U ≫ g) : f = g := by
  exact (cancel_epi (π U)).1 h

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

/-- Naturality of the canonical normalized quotient map. -/
@[reassoc, stacks 019I "canonical normalized quotient naturality"]
theorem π.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ π V = π U ≫ functor.map f := by
  change (alternatingCofaceMapComplex A).map f ≫ cokernel.π (degenerate.ι V) =
    cokernel.π (degenerate.ι U) ≫
      cokernel.desc (degenerate.ι U)
        ((alternatingCofaceMapComplex A).map f ≫ cokernel.π (degenerate.ι V)) _
  exact (cokernel.π_desc _ _ _).symm

/-- The canonical normalized quotient maps form a natural transformation. -/
@[stacks 019I "canonical normalized quotient natural transformation"]
noncomputable def π.natTrans :
    alternatingCofaceMapComplex A ⟶ functor where
  app U := π U
  naturality _ _ f := π.naturality f

/-- The component of the canonical normalized quotient natural transformation. -/
@[simp, stacks 019I "canonical normalized quotient natural transformation component"]
theorem π.natTrans.app (U : CosimplicialObject A) :
    (π.natTrans (A := A)).app U = π U := rfl

end Functorial

section Split

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hE

/-- The complementary projector on alternating cochains. -/
@[stacks 019I "canonical normalized quotient complementary projector"]
noncomputable def complement (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  𝟙 _ - degenerate.projector U

set_option backward.isDefEq.respectTransparency false in
/-- The canonical degenerate inclusion is annihilated by the complementary projector. -/
@[reassoc, stacks 019I "canonical normalized quotient complement annihilation"]
theorem degenerate_ι_comp_complement (U : CosimplicialObject A) :
    degenerate.ι U ≫ complement U = 0 := by
  have hr : degenerate.ι U ≫ degenerate.ρ U = 𝟙 (degenerate.obj U) := by
    unfold degenerate.ι degenerate.ρ
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    unfold degenerate.opposite.ι degenerate.opposite.ρ
    rw [← Functor.map_comp, ← op_comp, QInfty.fromImage_comp_toImage]
    simp
  simp only [complement, degenerate.projector, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]

/-- A section of the canonical normalized quotient, obtained by descending the complement. -/
@[stacks 019I "canonical normalized quotient section"]
noncomputable def ι (U : CosimplicialObject A) :
    obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  cokernel.desc (degenerate.ι U) (complement U)
    (degenerate_ι_comp_complement U)

/-- The canonical normalized quotient section is a right inverse of the quotient map. -/
@[reassoc, stacks 019I "canonical normalized quotient section quotient identity"]
theorem ι_comp_π (U : CosimplicialObject A) :
    ι U ≫ π U = 𝟙 (obj (A := A) U) := by
  apply hom_ext U
  rw [← Category.assoc]
  change (cokernel.π (degenerate.ι U) ≫
    cokernel.desc (degenerate.ι U) (complement U) _) ≫ π U = _
  rw [cokernel.π_desc]
  simp only [complement, degenerate.projector, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, degenerate_ι_comp_π, comp_zero,
    sub_zero, Category.comp_id]

/-- The quotient followed by its canonical section is the complementary projector. -/
@[reassoc, stacks 019I "canonical normalized quotient projector formula"]
theorem π_comp_ι (U : CosimplicialObject A) :
    π U ≫ ι U = complement U := by
  exact cokernel.π_desc (degenerate.ι U) (complement U) _

namespace ι

/-- A canonical normalized quotient section with its quotient retraction. -/
@[stacks 019I "canonical normalized quotient component split monomorphism"]
noncomputable def appSplitMono (U : CosimplicialObject A) : SplitMono (ι U) where
  retraction := π U
  id := ι_comp_π U

/-- Every canonical normalized quotient section is split monic. -/
@[instance, stacks 019I "canonical normalized quotient component split monomorphism instance"]
theorem appIsSplitMono (U : CosimplicialObject A) : IsSplitMono (ι U) := ⟨⟨ι.appSplitMono U⟩⟩

end ι

namespace π

/-- A canonical normalized quotient with its complementary section. -/
@[stacks 019I "canonical normalized quotient component split epimorphism"]
noncomputable def appSplitEpi (U : CosimplicialObject A) : SplitEpi (π U) where
  section_ := ι U
  id := ι_comp_π U

/-- Every canonical normalized quotient is split epic. -/
@[instance, stacks 019I "canonical normalized quotient component split epimorphism instance"]
theorem appIsSplitEpi (U : CosimplicialObject A) : IsSplitEpi (π U) := ⟨⟨π.appSplitEpi U⟩⟩

end π

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

set_option backward.isDefEq.respectTransparency false in
/-- The canonical normalized quotient section is natural in the cosimplicial object. -/
@[reassoc, stacks 019I "canonical normalized quotient section naturality"]
theorem ι.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ ι V = ι U ≫ (alternatingCofaceMapComplex A).map f := by
  apply hom_ext U
  rw [← Category.assoc, ← π.naturality, Category.assoc, π_comp_ι,
    ← Category.assoc, π_comp_ι]
  have hp : (alternatingCofaceMapComplex A).map f ≫ degenerate.projector V =
      degenerate.projector U ≫ (alternatingCofaceMapComplex A).map f := by
    have hρ : (alternatingCofaceMapComplex A).map f ≫ degenerate.ρ V =
        degenerate.ρ U ≫ degenerate.functor.map f :=
      (degenerate.ρ.natTrans (A := A)).naturality f
    have hι : degenerate.functor.map f ≫ degenerate.ι V =
        degenerate.ι U ≫ (alternatingCofaceMapComplex A).map f :=
      (degenerate.ι.natTrans (A := A)).naturality f
    unfold degenerate.projector
    rw [← Category.assoc, hρ, Category.assoc, hι, ← Category.assoc]
  simpa only [complement, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.id_comp] using
    congrArg (fun g => (alternatingCofaceMapComplex A).map f - g) hp

/-- The canonical normalized quotient sections form a natural transformation. -/
@[stacks 019I "canonical normalized quotient section natural transformation"]
noncomputable def ι.natTrans :
    functor (A := A) ⟶ alternatingCofaceMapComplex A where
  app U := ι U
  naturality _ _ f := ι.naturality f

/-- The component of the canonical normalized quotient section transformation. -/
@[simp, stacks 019I "canonical normalized quotient section transformation component"]
theorem ι.natTrans.app (U : CosimplicialObject A) :
    (ι.natTrans (A := A)).app U = ι U := rfl

/-- The canonical normalized quotient section and quotient form a natural retract. -/
@[reassoc, stacks 019I "canonical normalized quotient natural retract law"]
theorem ι.natTrans_comp_π :
    ι.natTrans (A := A) ≫ π.natTrans (A := A) = 𝟙 (functor (A := A)) := by
  apply NatTrans.ext
  funext U
  exact ι_comp_π U

namespace ι

/-- The natural canonical normalized quotient section with its retraction. -/
@[stacks 019I "canonical normalized quotient natural split monomorphism"]
noncomputable def splitMono : SplitMono (ι.natTrans (A := A)) where
  retraction := π.natTrans (A := A)
  id := ι.natTrans_comp_π (A := A)

/-- The natural canonical normalized quotient section is split monic. -/
@[instance, stacks 019I "canonical normalized quotient natural split monomorphism instance"]
theorem isSplitMono : IsSplitMono (ι.natTrans (A := A)) := ⟨⟨ι.splitMono⟩⟩

end ι

namespace π

/-- The natural canonical normalized quotient with its section. -/
@[stacks 019I "canonical normalized quotient natural split epimorphism"]
noncomputable def splitEpi : SplitEpi (π.natTrans (A := A)) where
  section_ := ι.natTrans (A := A)
  id := ι.natTrans_comp_π (A := A)

/-- The natural canonical normalized quotient is split epic. -/
@[instance, stacks 019I "canonical normalized quotient natural split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (π.natTrans (A := A)) := ⟨⟨π.splitEpi⟩⟩

end π

set_option backward.isDefEq.respectTransparency false in
/-- The canonical normalized image functor factors through its section and quotient. -/
@[reassoc, stacks 019I "canonical normalized quotient map factorization"]
theorem map_eq_factorization {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f =
      ι U ≫ (alternatingCofaceMapComplex A).map f ≫ π V := by
  rw [← Category.assoc, ← ι.naturality, Category.assoc, ι_comp_π]
  exact (Category.comp_id (functor.map f)).symm

end Functorial

end Split

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

section Source

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasFiniteCoproducts A] [HasImages A] [HasCokernels A] [HasEqualizers A]

/-- The public normalized complex is the actual first-coface image quotient. -/
def obj (U : CosimplicialObject A) : CochainComplex A ℕ := sourceNormalized.complex U

/-- The public normalized functor uses the same source quotient owner. -/
def functor : CosimplicialObject A ⥤ CochainComplex A ℕ := sourceNormalized.functor

@[simp] theorem functor_obj (U : CosimplicialObject A) :
    (functor (A := A)).obj U = obj U := rfl

/-- The actual source quotient map from alternating cochains. -/
def π (U : CosimplicialObject A) : (alternatingCofaceMapComplex A).obj U ⟶ obj U :=
  sourceNormalized.projection U

instance π_epi (U : CosimplicialObject A) : Epi (π U) :=
  sourceNormalized.projection_epi U

/-- Descent imposes the source's first-coface relations, degree by degree. -/
def desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : ∀ n, sourceNormalized.KillsCofaces U n (f.f n)) : obj U ⟶ K :=
  sourceNormalized.descChain U f h

@[reassoc (attr := simp)] theorem π_desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : ∀ n, sourceNormalized.KillsCofaces U n (f.f n)) : π U ≫ desc U f h = f :=
  sourceNormalized.projection_descChain U f h

@[ext] theorem hom_ext (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    {f g : obj U ⟶ K} (h : π U ≫ f = π U ≫ g) : f = g :=
  sourceNormalized.chain_hom_ext U h

@[reassoc] theorem π.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ π V = π U ≫ functor.map f :=
  (sourceNormalized.projectionNatTrans (A := A)).naturality f

def π.natTrans : alternatingCofaceMapComplex A ⟶ functor :=
  sourceNormalized.projectionNatTrans

@[simp] theorem π.natTrans.app (U : CosimplicialObject A) :
    (π.natTrans (A := A)).app U = π U := rfl

end Source

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The default source section, constructed through the two specified cokernels. -/
def ι (U : CosimplicialObject A) : obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  sourceNormalized.sourceSection U

/-- The source projector, distinct from the historical transported complement. -/
def projector (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  sourceNormalized.sourceProjector U

@[reassoc (attr := simp)] theorem ι_comp_π (U : CosimplicialObject A) :
    ι U ≫ π U = 𝟙 _ := sourceNormalized.sourceSection_projection U

@[reassoc] theorem π_comp_ι (U : CosimplicialObject A) :
    π U ≫ ι U = projector U := rfl

@[reassoc] theorem ι_comp_σ (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    (ι U).f (n + 1) ≫ U.σ i = 0 := sourceNormalized.sourceSection_comp_σ U n i

theorem projector_f_one (U : CosimplicialObject A) :
    (projector U).f 1 = 𝟙 _ - U.σ (0 : Fin 1) ≫ U.δ (0 : Fin 2) :=
  sourceNormalized.sourceProjector_f_one U

@[reassoc] theorem ι.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ ι V = ι U ≫ (alternatingCofaceMapComplex A).map f :=
  sourceNormalized.sourceSection_naturality f

@[reassoc] theorem projector.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ projector V =
      projector U ≫ (alternatingCofaceMapComplex A).map f :=
  sourceNormalized.sourceProjector_naturality f

def ι.natTrans : functor (A := A) ⟶ alternatingCofaceMapComplex A where
  app := ι
  naturality _ _ f := ι.naturality f

@[simp] theorem ι.natTrans.app (U : CosimplicialObject A) :
    (ι.natTrans (A := A)).app U = ι U := rfl

@[reassoc (attr := simp)] theorem ι.natTrans_comp_π :
    ι.natTrans (A := A) ≫ π.natTrans = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  exact ι_comp_π U

def ι.appSplitMono (U : CosimplicialObject A) : SplitMono (ι U) where
  retraction := π U
  id := ι_comp_π U

instance ι.appIsSplitMono (U : CosimplicialObject A) : IsSplitMono (ι U) :=
  ⟨⟨ι.appSplitMono U⟩⟩

def π.appSplitEpi (U : CosimplicialObject A) : SplitEpi (π U) where
  section_ := ι U
  id := ι_comp_π U

instance π.appIsSplitEpi (U : CosimplicialObject A) : IsSplitEpi (π U) :=
  ⟨⟨π.appSplitEpi U⟩⟩

def ι.splitMono : SplitMono (ι.natTrans (A := A)) where
  retraction := π.natTrans
  id := ι.natTrans_comp_π

instance ι.isSplitMono : IsSplitMono (ι.natTrans (A := A)) := ⟨⟨ι.splitMono⟩⟩

def π.splitEpi : SplitEpi (π.natTrans (A := A)) where
  section_ := ι.natTrans
  id := ι.natTrans_comp_π

instance π.isSplitEpi : IsSplitEpi (π.natTrans (A := A)) := ⟨⟨π.splitEpi⟩⟩

@[reassoc] theorem map_eq_factorization {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f = ι U ≫ (alternatingCofaceMapComplex A).map f ≫ π V := by
  change sourceNormalized.complexMap f =
    sourceNormalized.sourceSection U ≫ (alternatingCofaceMapComplex A).map f ≫
      sourceNormalized.projection V
  have h : sourceNormalized.complexMap f ≫ sourceNormalized.sourceSection V =
      sourceNormalized.sourceSection U ≫ (alternatingCofaceMapComplex A).map f :=
    sourceNormalized.sourceSection_naturality f
  calc
    sourceNormalized.complexMap f =
        sourceNormalized.complexMap f ≫ 𝟙 (sourceNormalized.complex V) := (Category.comp_id _).symm
    _ = sourceNormalized.complexMap f ≫
        (sourceNormalized.sourceSection V ≫ sourceNormalized.projection V) := by
      rw [sourceNormalized.sourceSection_projection]
    _ = _ := by rw [← Category.assoc, h, Category.assoc]

end Abelian
end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false

/-- The historical complement is exactly the unopposite simplicial Moore projector. -/
theorem complement_f (U : CosimplicialObject A) (n : ℕ) :
    (complement U).f n = ((PInfty (X := U.op)).f n).unop := by
  let e := alternatingCoface.opposite.appIso U
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  have hQ : degenerate.projector U =
      e.hom ≫ F.map (QInfty (X := U.op)).op ≫ e.inv := by
    dsimp only [degenerate.projector, degenerate.ρ, degenerate.ι,
      degenerate.opposite.ρ, degenerate.opposite.ι]
    rw [Category.assoc, ← Category.assoc (F.map (QInfty.fromImage U.op).op),
      ← F.map_comp, ← op_comp, QInfty.toImage_comp_fromImage]
  have hq : (degenerate.projector U).f n = ((QInfty (X := U.op)).f n).unop := by
    rw [hQ]
    change (𝟙 (U.obj ⦋n⦌)) ≫ (((QInfty (X := U.op)).f n).unop ≫ 𝟙 (U.obj ⦋n⦌)) = _
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [complement, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, hq]
  have hpq : ((PInfty (X := U.op)).f n).unop + ((QInfty (X := U.op)).f n).unop =
      𝟙 (U.obj ⦋n⦌) := by
    have h := congrArg Quiver.Hom.unop (PInfty_f_add_QInfty_f (X := U.op) n)
    simp only [unop_add, unop_id] at h
    change ((PInfty (X := U.op)).f n).unop + ((QInfty (X := U.op)).f n).unop =
      𝟙 (U.obj ⦋n⦌) at h
    exact h
  exact ((eq_sub_iff_add_eq).2 hpq).symm

/-- The historical section also lands in the common codegeneracy kernel. -/
@[reassoc] theorem ι_comp_σ (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    (ι U).f (n + 1) ≫ U.σ i = 0 := by
  have hz : (π U).f (n + 1) ≫ ((ι U).f (n + 1) ≫ U.σ i) = 0 := by
    rw [← Category.assoc,
      show (π U).f (n + 1) ≫ (ι U).f (n + 1) = (complement U).f (n + 1) from
        HomologicalComplex.congr_hom (π_comp_ι U) (n + 1), complement_f]
    exact congrArg Quiver.Hom.unop (σ_comp_PInfty U.op i)
  have hr := HomologicalComplex.congr_hom (ι_comp_π U) (n + 1)
  change (ι U).f (n + 1) ≫ (π U).f (n + 1) = 𝟙 _ at hr
  simpa only [← Category.assoc, hr, Category.id_comp, comp_zero] using
    congrArg (fun g => (ι U).f (n + 1) ≫ g) hz

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported
