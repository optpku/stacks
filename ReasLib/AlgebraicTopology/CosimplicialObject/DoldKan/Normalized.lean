module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Moore
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.MooreComparison
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Equivalence
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Normalized cochain complexes of cosimplicial objects

This facade preserves the historical import path while semantic leaves own the quotient model,
transported Moore model, their comparison, and the resulting equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open AlgebraicTopology.DoldKan

universe u v

namespace CategoryTheory.CosimplicialObject.sourceNormalizedCochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

attribute [local instance] Abelian.hasFiniteBiproducts

namespace reversedMoore

set_option backward.isDefEq.respectTransparency false

/-- The signed reversal followed by the transported Moore projection. -/
def projection (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶
      normalizedMooreCochainComplex (DoldKan.reversal.obj U) :=
  (DoldKan.reversal.iso U).hom ≫ normalizedMooreCochainComplex.π (DoldKan.reversal.obj U)

@[simp] theorem projection_f (U : CosimplicialObject A) (n : ℕ) :
    (projection U).f n = DoldKan.reversal.sign n •
      (normalizedMooreCochainComplex.π (DoldKan.reversal.obj U)).f n := by
  simp [projection, Preadditive.zsmul_comp]

/-- The signed reversed projection annihilates the actual first-coface presentation. -/
theorem cofaceMap_comp_projection (U : CosimplicialObject A) (n : ℕ) :
    sourceDegenerateCochains.cofaceMap U n ≫ (projection U).f (n + 1) = 0 := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, sourceDegenerateCochains.ι_cofaceMap, projection_f]
  simp only [sourceDegenerateCochains.coface_eq_δ, Preadditive.comp_zsmul,
    normalizedMooreCochainComplex.first_coface_comp_reversed_π, smul_zero, comp_zero]

/-- The degreewise comparison descends the specified signed projection, using cokernels. -/
def toMooreX (U : CosimplicialObject A) :
    (n : ℕ) → X U n ⟶ (normalizedMooreCochainComplex (DoldKan.reversal.obj U)).X n
  | 0 => (projection U).f 0
  | n + 1 => cokernel.desc _ ((projection U).f (n + 1)) (cofaceMap_comp_projection U n)

@[reassoc] theorem π_comp_toMooreX (U : CosimplicialObject A) (n : ℕ) :
    π U n ≫ toMooreX U n = (projection U).f n := by
  cases n with
  | zero => simp [π, toMooreX]
  | succ n => exact cokernel.π_desc _ _ _

/-- The comparison respects the source signed last-coface differential. -/
theorem toMooreX_comm (U : CosimplicialObject A) (n : ℕ) :
    toMooreX U n ≫ (normalizedMooreCochainComplex (DoldKan.reversal.obj U)).d n (n + 1) =
      d U n ≫ toMooreX U (n + 1) := by
  apply (cancel_epi (π U n)).1
  rw [← Category.assoc, π_comp_toMooreX, (projection U).comm]
  have h := (quotientMap U).comm n (n + 1)
  change π U n ≫ (complex U).d n (n + 1) =
    ((alternatingCofaceMapComplex A).obj U).d n (n + 1) ≫ π U (n + 1) at h
  rw [complex_d] at h
  rw [← Category.assoc, h, Category.assoc, π_comp_toMooreX]

/-- The actual source quotient maps to the reversed transported Moore model. The formula
is signed and contains its Moore projection; it is not a bare quotient identification. -/
def toMoore (U : CosimplicialObject A) :
    complex U ⟶ normalizedMooreCochainComplex (DoldKan.reversal.obj U) :=
  CochainComplex.ofHom (toMooreX U) (fun n => by
    simpa only [complex, CochainComplex.of_d] using toMooreX_comm U n)

@[reassoc] theorem quotientMap_comp_toMoore (U : CosimplicialObject A) :
    quotientMap U ≫ toMoore U = projection U := by
  ext n
  exact π_comp_toMooreX U n

/-- The source quotient, viewed oppositely, factors through the actual intersection
of higher-face kernels of the reversed simplicial object. -/
theorem quotient_factors (U : CosimplicialObject A) (n : ℕ) :
    (NormalizedMooreComplex.objX (DoldKan.reversal.obj U).op n).Factors (π U n).op := by
  cases n with
  | zero => exact Subobject.top_factors _
  | succ n =>
    rw [NormalizedMooreComplex.objX_add_one]
    apply (Subobject.finset_inf_factors _).mpr
    intro i _
    apply kernelSubobject_factors
    change (π U (n + 1)).op ≫ ((DoldKan.reversal.obj U).δ i.succ).op = 0
    rw [DoldKan.reversal.δ, Fin.rev_succ]
    simpa only [sourceDegenerateCochains.coface_eq_δ, op_comp, op_zero] using
      congrArg Quiver.Hom.op (δ_comp_π U n i.rev)

/-- Explicit inverse components, obtained by the kernel universal property, with the
same forced reversal signs. -/
def fromMooreX (U : CosimplicialObject A) (n : ℕ) :
    (normalizedMooreCochainComplex (DoldKan.reversal.obj U)).X n ⟶ X U n :=
  DoldKan.reversal.sign n • (Subobject.factorThru
    (NormalizedMooreComplex.objX (DoldKan.reversal.obj U).op n) (π U n).op
      (quotient_factors U n)).unop

@[reassoc] theorem moore_π_comp_fromMooreX (U : CosimplicialObject A) (n : ℕ) :
    (normalizedMooreCochainComplex.π (DoldKan.reversal.obj U)).f n ≫ fromMooreX U n =
      DoldKan.reversal.sign n • π U n := by
  rw [fromMooreX, Preadditive.comp_zsmul, normalizedMooreCochainComplex.π.f,
    inclusionOfMooreComplexMap_f, ← unop_comp, Subobject.factorThru_arrow]
  rfl

@[reassoc] theorem toMooreX_comp_fromMooreX (U : CosimplicialObject A) (n : ℕ) :
    toMooreX U n ≫ fromMooreX U n = 𝟙 _ := by
  apply (cancel_epi (π U n)).1
  rw [← Category.assoc, π_comp_toMooreX, projection_f,
    Preadditive.zsmul_comp, moore_π_comp_fromMooreX, smul_smul,
    DoldKan.reversal.sign_sq, one_smul, Category.comp_id]

@[reassoc] theorem fromMooreX_comp_toMooreX (U : CosimplicialObject A) (n : ℕ) :
    fromMooreX U n ≫ toMooreX U n = 𝟙 _ := by
  let V := DoldKan.reversal.obj U
  have hr := congrArg (fun g => g.f n) (normalizedMooreCochainComplex.ι_comp_π V)
  change (normalizedMooreCochainComplex.ι V).f n ≫
    (normalizedMooreCochainComplex.π V).f n = 𝟙 _ at hr
  have h : (normalizedMooreCochainComplex.π V).f n ≫
      (fromMooreX U n ≫ toMooreX U n) = (normalizedMooreCochainComplex.π V).f n := by
    rw [← Category.assoc, moore_π_comp_fromMooreX, Preadditive.zsmul_comp,
      π_comp_toMooreX, projection_f, smul_smul, DoldKan.reversal.sign_sq, one_smul]
  have hh := congrArg (fun g => (normalizedMooreCochainComplex.ι V).f n ≫ g) h
  simpa only [← Category.assoc, hr, Category.id_comp] using hh

/-- The actual source quotient and the reversed transported Moore model, with explicit
forward and inverse components. -/
def iso (U : CosimplicialObject A) :
    complex U ≅ normalizedMooreCochainComplex (DoldKan.reversal.obj U) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := toMooreX U n
      inv := fromMooreX U n
      hom_inv_id := toMooreX_comp_fromMooreX U n
      inv_hom_id := fromMooreX_comp_toMooreX U n })
    (fun i j _ => (toMoore U).comm i j)

@[simp] theorem iso_hom (U : CosimplicialObject A) : (iso U).hom = toMoore U := by
  ext n
  rfl

/-- The source quotient section obtained from the actual comparison and Moore retract. -/
def section_ (U : CosimplicialObject A) :
    complex U ⟶ (alternatingCofaceMapComplex A).obj U :=
  (iso U).hom ≫ normalizedMooreCochainComplex.ι (DoldKan.reversal.obj U) ≫
    (DoldKan.reversal.iso U).inv

/-- The source projector is the conjugate of the Moore projector under signed reversal. -/
def projector (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  (DoldKan.reversal.iso U).hom ≫
    normalizedMooreCochainComplex.π (DoldKan.reversal.obj U) ≫
    normalizedMooreCochainComplex.ι (DoldKan.reversal.obj U) ≫
    (DoldKan.reversal.iso U).inv

@[reassoc] theorem quotientMap_comp_section (U : CosimplicialObject A) :
    quotientMap U ≫ section_ U = projector U := by
  simp only [section_, projector, ← Category.assoc, iso_hom, quotientMap_comp_toMoore,
    projection]

@[reassoc] theorem section_comp_quotientMap (U : CosimplicialObject A) :
    section_ U ≫ quotientMap U = 𝟙 _ := by
  apply (cancel_mono (iso U).hom).1
  simp only [Category.assoc, iso_hom, quotientMap_comp_toMoore, Category.id_comp]
  simp only [section_, iso_hom, projection, Category.assoc, Iso.inv_hom_id_assoc,
    normalizedMooreCochainComplex.ι_comp_π, Category.comp_id]

/-- Naturality of the signed projection before quotient descent. -/
@[reassoc] theorem projection_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ projection V =
      projection U ≫ normalizedMooreCochainComplex.functor.map
        (Functor.whiskerLeft SimplexCategory.rev f) := by
  simp only [projection, ← Category.assoc]
  erw [DoldKan.reversal.naturality, Category.assoc,
    normalizedMooreCochainComplex.π.naturality
      (U := DoldKan.reversal.obj U) (V := DoldKan.reversal.obj V)
      (Functor.whiskerLeft SimplexCategory.rev f)]
  simp only [Category.assoc]

/-- The descended comparison is natural in the original cosimplicial object. -/
@[reassoc] theorem naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    sourceNormalizedCochainComplex.map f ≫ toMoore V =
      toMoore U ≫ normalizedMooreCochainComplex.functor.map
        (Functor.whiskerLeft SimplexCategory.rev f) := by
  ext n
  apply (cancel_epi (π U n)).1
  change π U n ≫ (mapX f n ≫ toMooreX V n) =
    π U n ≫ (toMooreX U n ≫ _)
  rw [← Category.assoc, π_comp_mapX, Category.assoc, π_comp_toMooreX,
    ← Category.assoc, π_comp_toMooreX]
  exact congrArg (fun g => g.f n) (projection_naturality f)

/-- The source normalization functor is naturally isomorphic to reversed transported Moore
cochains. All components and their inverses above are given by canonical universal properties. -/
def natIso : sourceNormalizedCochainComplex.functor (A := A) ≅
    DoldKan.reversal.functor ⋙ normalizedMooreCochainComplex.functor :=
  NatIso.ofComponents iso (fun f => by
    change sourceNormalizedCochainComplex.map f ≫ toMoore _ =
      toMoore _ ≫ normalizedMooreCochainComplex.functor.map
        (Functor.whiskerLeft SimplexCategory.rev f)
    exact naturality f)

@[reassoc] theorem section_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    sourceNormalizedCochainComplex.map f ≫ section_ V =
      section_ U ≫ (alternatingCofaceMapComplex A).map f := by
  simp only [section_, iso_hom, ← Category.assoc]
  erw [naturality]
  simp only [Category.assoc]
  erw [normalizedMooreCochainComplex.ι.naturality_assoc
    (U := DoldKan.reversal.obj U) (V := DoldKan.reversal.obj V)
    (Functor.whiskerLeft SimplexCategory.rev f)]
  erw [DoldKan.reversal.inv_naturality] <;> simp only [Category.assoc]

/-- The section's differential formula uses the actual signed last-coface source differential. -/
theorem section_differential (U : CosimplicialObject A) (n : ℕ) :
    (section_ U).f n ≫ ((alternatingCofaceMapComplex A).obj U).d n (n + 1) =
      d U n ≫ (section_ U).f (n + 1) := by
  simpa only [complex_d] using (section_ U).comm n (n + 1)

@[reassoc] theorem projector_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ projector V =
      projector U ≫ (alternatingCofaceMapComplex A).map f := by
  rw [← quotientMap_comp_section, ← quotientMap_comp_section]
  have hq := (quotientNatTrans (A := A)).naturality f
  change (alternatingCofaceMapComplex A).map f ≫ quotientMap V =
    quotientMap U ≫ sourceNormalizedCochainComplex.map f at hq
  erw [← Category.assoc, hq, Category.assoc, section_naturality]
  simp only [Category.assoc]

@[reassoc] theorem projector_idempotent (U : CosimplicialObject A) :
    projector U ≫ projector U = projector U := by
  simp only [← quotientMap_comp_section, Category.assoc,
    section_comp_quotientMap_assoc, Category.id_comp]

@[reassoc] theorem projector_comp_quotientMap (U : CosimplicialObject A) :
    projector U ≫ quotientMap U = quotientMap U := by
  rw [← quotientMap_comp_section, Category.assoc, section_comp_quotientMap,
    Category.comp_id]

/-- In each degree the scalar signs cancel in conjugating the Moore projector. -/
@[simp] theorem projector_f (U : CosimplicialObject A) (n : ℕ) :
    (projector U).f n =
      (normalizedMooreCochainComplex.π (DoldKan.reversal.obj U)).f n ≫
        (normalizedMooreCochainComplex.ι (DoldKan.reversal.obj U)).f n := by
  simp only [projector, HomologicalComplex.comp_f, DoldKan.reversal.iso_hom_f,
    DoldKan.reversal.iso_inv_f, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, smul_smul, DoldKan.reversal.sign_sq, one_smul]

/-- The two comparison composites are identities, with no inverse extracted from `IsIso`. -/
@[reassoc] theorem hom_inv_id (U : CosimplicialObject A) :
    (iso U).hom ≫ (iso U).inv = 𝟙 _ := (iso U).hom_inv_id

@[reassoc] theorem inv_hom_id (U : CosimplicialObject A) :
    (iso U).inv ≫ (iso U).hom = 𝟙 _ := (iso U).inv_hom_id

end reversedMoore
end CategoryTheory.CosimplicialObject.sourceNormalizedCochainComplex

namespace CategoryTheory.CosimplicialObject.normalizedMooreCochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false

/-- The transported Moore projector has the actual simplicial projector as component. -/
theorem projector_f (U : CosimplicialObject A) (n : ℕ) :
    (π U).f n ≫ (ι U).f n = ((PInfty (X := U.op)).f n).unop := by
  rw [π.f, ι.f, ← unop_comp]
  exact congrArg Quiver.Hom.unop
    (HomologicalComplex.congr_hom
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap U.op) n)

/-- Every Moore section takes values in the common kernels of all codegeneracies. -/
@[reassoc] theorem ι_comp_σ (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    (ι U).f (n + 1) ≫ U.σ i = 0 := by
  have hz : ((PInfty (X := U.op)).f (n + 1)).unop ≫ U.σ i = 0 := by
    exact congrArg Quiver.Hom.unop (σ_comp_PInfty U.op i)
  rw [← projector_f] at hz
  have hr := HomologicalComplex.congr_hom (ι_comp_π U) (n + 1)
  change (ι U).f (n + 1) ≫ (π U).f (n + 1) = 𝟙 _ at hr
  have hh := congrArg (fun g => (ι U).f (n + 1) ≫ g) hz
  simpa only [← Category.assoc, hr, Category.id_comp, comp_zero] using hh

/-- The common kernel condition for all codegeneracies in a fixed degree. -/
def KillsCodegeneracies (U : CosimplicialObject A) :
    (n : ℕ) → {T : A} → (T ⟶ U.obj ⦋n⦌) → Prop
  | 0, _, _ => True
  | n + 1, _, f => ∀ i : Fin (n + 1), f ≫ U.σ i = 0

/-- On the common codegeneracy kernel the Moore projector acts as the identity. -/
@[reassoc] theorem comp_projector_eq_self (U : CosimplicialObject A) (n : ℕ)
    {T : A} (f : T ⟶ U.obj ⦋n⦌)
    (h : KillsCodegeneracies U n f) :
    f ≫ ((π U).f n ≫ (ι U).f n) = f := by
  rw [projector_f]
  have hd : DegeneraciesVanish (X := U.op) (n := n) f.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true (X := U.op) f.op).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff (X := U.op) (n := n) f.op).2
      intro i
      exact congrArg Quiver.Hom.op (h i)
  have hz := (degeneraciesVanish_iff_QInfty_f_comp (X := U.op) (n := n) f.op).1 hd
  have hpq := congrArg (fun g => g ≫ f.op) (PInfty_f_add_QInfty_f (X := U.op) n)
  rw [Preadditive.add_comp, hz, add_zero, Category.id_comp] at hpq
  exact congrArg Quiver.Hom.unop hpq

end CategoryTheory.CosimplicialObject.normalizedMooreCochainComplex

namespace CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false

/-- The source section uses the explicit comparison of the two first-coface cokernels. -/
def sourceSection (U : CosimplicialObject A) :
    complex U ⟶ (alternatingCofaceMapComplex A).obj U :=
  (cofaceQuotientIso U).hom ≫ sourceNormalizedCochainComplex.reversedMoore.section_ U

/-- The actual source projector; in degree one it removes the first coface. -/
def sourceProjector (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  projection U ≫ sourceSection U

@[reassoc] theorem sourceSection_projection (U : CosimplicialObject A) :
    sourceSection U ≫ projection U = 𝟙 _ := by
  apply (cancel_mono (cofaceQuotientIso U).hom).1
  simp only [sourceSection, Category.assoc, projection_cofaceQuotientIso_hom,
    sourceNormalizedCochainComplex.reversedMoore.section_comp_quotientMap,
    Category.comp_id, Category.id_comp]

@[reassoc] theorem projection_sourceSection (U : CosimplicialObject A) :
    projection U ≫ sourceSection U = sourceProjector U := rfl

@[simp] theorem sourceProjector_eq (U : CosimplicialObject A) :
    sourceProjector U = sourceNormalizedCochainComplex.reversedMoore.projector U := by
  rw [sourceProjector, sourceSection, ← Category.assoc,
    projection_cofaceQuotientIso_hom,
    sourceNormalizedCochainComplex.reversedMoore.quotientMap_comp_section]

@[reassoc] theorem sourceSection_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ sourceSection V = sourceSection U ≫ (alternatingCofaceMapComplex A).map f := by
  have hs : sourceNormalizedCochainComplex.functor.map f ≫
      sourceNormalizedCochainComplex.reversedMoore.section_ V =
      sourceNormalizedCochainComplex.reversedMoore.section_ U ≫
        (alternatingCofaceMapComplex A).map f :=
    sourceNormalizedCochainComplex.reversedMoore.section_naturality f
  rw [sourceSection, sourceSection, ← Category.assoc, cofaceQuotientIso_naturality,
    Category.assoc, hs]
  simp only [Category.assoc]

@[reassoc] theorem sourceProjector_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ sourceProjector V =
      sourceProjector U ≫ (alternatingCofaceMapComplex A).map f := by
  simpa only [sourceProjector_eq] using
    sourceNormalizedCochainComplex.reversedMoore.projector_naturality f

/-- The source section takes values in every codegeneracy kernel. -/
@[reassoc] theorem sourceSection_comp_σ (U : CosimplicialObject A) (n : ℕ)
    (i : Fin (n + 1)) : (sourceSection U).f (n + 1) ≫ U.σ i = 0 := by
  dsimp only [sourceSection, sourceNormalizedCochainComplex.reversedMoore.section_,
    HomologicalComplex.comp_f]
  simp only [reversal.iso_inv_f, Preadditive.comp_zsmul, Category.comp_id,
    Preadditive.zsmul_comp, Category.assoc]
  have h := normalizedMooreCochainComplex.ι_comp_σ (reversal.obj U) n i.rev
  rw [reversal.σ, Fin.rev_rev] at h
  simp only [h, comp_zero, smul_zero]

/-- Degree one is `1 - σ₀ ≫ δ₀`, with the source's first coface. -/
theorem sourceProjector_f_one (U : CosimplicialObject A) :
    (sourceProjector U).f 1 = 𝟙 _ - U.σ (0 : Fin 1) ≫ U.δ (0 : Fin 2) := by
  have hs : (sourceSection U).f 1 ≫ sourceNormalizedCochainComplex.degreeOneProjector U =
      (sourceSection U).f 1 := by
    dsimp only [sourceNormalizedCochainComplex.degreeOneProjector]
    simp only [Preadditive.comp_sub, ← Category.assoc,
      sourceSection_comp_σ, zero_comp, sub_zero]
    exact Category.comp_id _
  have hq := HomologicalComplex.congr_hom (projection_cofaceQuotientIso_hom U) 1
  change π U 1 ≫ (cofaceQuotientIso U).hom.f 1 =
    sourceNormalizedCochainComplex.π U 1 at hq
  have hr := HomologicalComplex.congr_hom (sourceSection_projection U) 1
  change (sourceSection U).f 1 ≫ π U 1 = 𝟙 _ at hr
  have hh : (sourceSection U).f 1 =
      (cofaceQuotientIso U).hom.f 1 ≫ sourceNormalizedCochainComplex.degreeOneSection U := by
    rw [← hs, ← sourceNormalizedCochainComplex.π_comp_degreeOneSection,
      ← Category.assoc, ← hq, ← Category.assoc, hr, Category.id_comp]
  change π U 1 ≫ (sourceSection U).f 1 = _
  rw [hh, ← Category.assoc, hq, sourceNormalizedCochainComplex.π_comp_degreeOneSection]
  rfl

end CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized
