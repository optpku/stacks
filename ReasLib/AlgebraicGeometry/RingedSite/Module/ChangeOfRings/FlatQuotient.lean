module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension.Monoidal
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Tensoring a short exact sequence with flat quotient

The injectivity argument is the diagram chase of Stacks, Lemma 03EX. It uses a
flat cover of the specified tensor factor, rather than flatness of that factor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FlatQuotient

/-- The injectivity part of the three-by-three diagram chase. The columns are
right exact, the top row is exact, the middle left arrow is mono, and the upper
right vertical arrow is mono. -/
theorem mono_bottom_left
    {D : Type*} [Category* D] [Abelian D]
    {A B C : ShortComplex D} (a : A ⟶ B) (b : B ⟶ C)
    (hcomp : a ≫ b = 0)
    (hB : B.Exact) [Epi A.g] [Mono C.f] [Mono a.τ₂]
    (htop : (ShortComplex.mk a.τ₁ b.τ₁
      (by simpa using congrArg (fun f => f.τ₁) hcomp)).Exact) :
    Mono a.τ₃ := by
  apply Preadditive.mono_of_cancel_zero
  intro T x hx
  obtain ⟨T₁, p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi A.g x
  letI := hp
  have hy' : (y ≫ a.τ₂) ≫ B.g = 0 := by
    rw [Category.assoc, a.comm₂₃, ← Category.assoc, ← hy,
      Category.assoc, hx, comp_zero]
  obtain ⟨T₂, q, hq, z, hz⟩ := hB.exact_up_to_refinements (y ≫ a.τ₂) hy'
  letI := hq
  have hz' : z ≫ b.τ₁ = 0 := by
    apply (cancel_mono C.f).1
    rw [zero_comp, Category.assoc, b.comm₁₂, ← Category.assoc, ← hz]
    have hab : a.τ₂ ≫ b.τ₂ = 0 := by
      simpa using congrArg (fun f => f.τ₂) hcomp
    simp only [Category.assoc, hab, comp_zero]
  obtain ⟨T₃, r, hr, t, ht⟩ := htop.exact_up_to_refinements z hz'
  letI := hr
  have heq : r ≫ q ≫ y = t ≫ A.f := by
    apply (cancel_mono a.τ₂).1
    simp only [Category.assoc]
    rw [← a.comm₁₂, ← Category.assoc t, ← ht]
    simp only [Category.assoc, hz]
  apply (cancel_epi p).1
  apply (cancel_epi q).1
  apply (cancel_epi r).1
  simp only [comp_zero]
  calc
    r ≫ q ≫ p ≫ x = (r ≫ q ≫ y) ≫ A.g := by
      simp only [Category.assoc, hy]
    _ = 0 := by rw [heq, Category.assoc, A.zero, comp_zero]

section Tensor

variable {D : Type*} [Category* D] [Abelian D]
variable [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
variable [∀ X : D, PreservesFiniteColimits (tensorRight X)]

/-- Tensoring a short exact sequence with flat quotient by an object supplied
with a flat presentation preserves short exactness. All cover data are explicit. -/
theorem tensorRight_of_presentation
    (S : ShortComplex D) (hS : S.ShortExact) (G : D)
    [CategoryTheory.MonoidalCategory.IsFlat S.X₃] (P : FlatPresentation G) :
    (S.map (tensorRight G)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  letI := P.isFlat
  letI := P.epi_map
  let K := ShortComplex.mk (kernel.ι P.map) P.map (kernel.condition P.map)
  have hK : K.ShortExact :=
    { exact := K.exact_of_f_is_kernel (kernelIsKernel P.map) }
  have hright (X : D) : PreservesFiniteColimits (tensorLeft X) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X).symm
  letI := hright
  let A := K.map (tensorLeft S.X₁)
  let B := K.map (tensorLeft S.X₂)
  let C := K.map (tensorLeft S.X₃)
  let a : A ⟶ B :=
    { τ₁ := S.f ▷ K.X₁
      τ₂ := S.f ▷ K.X₂
      τ₃ := S.f ▷ K.X₃
      comm₁₂ := by exact (whisker_exchange S.f K.f).symm
      comm₂₃ := by exact (whisker_exchange S.f K.g).symm }
  let b : B ⟶ C :=
    { τ₁ := S.g ▷ K.X₁
      τ₂ := S.g ▷ K.X₂
      τ₃ := S.g ▷ K.X₃
      comm₁₂ := by exact (whisker_exchange S.g K.f).symm
      comm₂₃ := by exact (whisker_exchange S.g K.g).symm }
  have hab : a ≫ b = 0 := by
    ext
    all_goals
      change S.f ▷ _ ≫ S.g ▷ _ = 0
      rw [← comp_whiskerRight, S.zero, MonoidalPreadditive.zero_whiskerRight]
  have hB : B.Exact :=
    hK.exact.map_of_epi_of_preservesCokernel _ hK.epi_g inferInstance
  have hC := hK.map_of_exact (tensorLeft S.X₃)
  have hmid := hS.map_of_exact (tensorRight P.source)
  letI : Mono C.f := hC.mono_f
  letI : Mono a.τ₂ := hmid.mono_f
  letI : Epi A.g := by
    change Epi ((tensorLeft S.X₁).map P.map)
    infer_instance
  have htop : (ShortComplex.mk a.τ₁ b.τ₁
      (by simpa using congrArg (fun f => f.τ₁) hab)).Exact :=
    hS.exact.map_of_epi_of_preservesCokernel (tensorRight K.X₁) hS.epi_g inferInstance
  letI : Mono (S.map (tensorRight G)).f := mono_bottom_left a b hab hB htop
  exact
    { exact := hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance
      epi_g := by
        change Epi ((tensorRight G).map S.g)
        infer_instance }

end Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}}

/-- Stacks 03EX, sheaf form: the tensor factor is arbitrary; only the quotient
of the original short exact sequence must be flat. -/
theorem tensorRight
    (S : ShortComplex (ringedSiteModuleCategory J O)) (hS : S.ShortExact)
    (G : ringedSiteModuleCategory J O) [IsFlat O S.X₃] :
    (S.map (MonoidalCategory.tensorRight G)).ShortExact :=
  tensorRight_of_presentation S hS G (FreeFlatCover.presentation G)

/-- The same result with the specified tensor factor on the left. -/
theorem tensorLeft
    (S : ShortComplex (ringedSiteModuleCategory J O)) (hS : S.ShortExact)
    (G : ringedSiteModuleCategory J O) [IsFlat O S.X₃] :
    (S.map (MonoidalCategory.tensorLeft G)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (S.mapNatIso (BraidedCategory.tensorLeftIsoTensorRight G).symm)
    (tensorRight S hS G)

omit [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})] in
/-- Arbitrary same-site scalar extension preserves the right-exact portion of a
short exact sequence. This does not require flatness of the structure map. -/
theorem extendAlong_exact_epi
    {O' : Sheaf J CommRingCat.{max u v}} (α : O ⟶ O')
    (S : ShortComplex (ringedSiteModuleCategory J O)) (hS : S.ShortExact) :
    (S.map (extendAlong α)).Exact ∧ Epi ((extendAlong α).map S.g) := by
  letI := hS.epi_g
  letI : (extendAlong α).IsLeftAdjoint := (extendRestrictAdj α).isLeftAdjoint
  exact ⟨hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance,
    inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension along an arbitrary structure-ring map preserves a short
exact sequence whose quotient is flat. No flatness of the ring map is needed. -/
theorem extendAlong
    {O' : Sheaf J CommRingCat.{max u v}} (α : O ⟶ O')
    (S : ShortComplex (ringedSiteModuleCategory J O)) (hS : S.ShortExact)
    [IsFlat O S.X₃] : (S.map (RingedSite.extendAlong α)).ShortExact := by
  let F := TensorScalarExtension.Commutative.scalarExtension α
  let R := restrictionAlong α
  let U : ringedSiteModuleCategory J O' := 𝟙_ _
  letI : R.Faithful :=
    { map_injective := by
        intro X Y f g h
        ext V x
        exact congrArg (fun k => k.val.app V x) h }
  let e : MonoidalCategory.tensorRight (R.obj U) ≅ F ⋙ R :=
    NatIso.ofComponents
      (fun M => TensorScalarExtension.Commutative.mixedProjectionFormulaIso α M U ≪≫
        R.mapIso (ρ_ (F.obj M)))
      (by
        intro M N f
        change f ▷ R.obj U ≫
            (TensorScalarExtension.Commutative.mixedProjectionFormulaHom α N U ≫
              R.map (ρ_ (F.obj N)).hom) =
          (TensorScalarExtension.Commutative.mixedProjectionFormulaHom α M U ≫
              R.map (ρ_ (F.obj M)).hom) ≫ R.map (F.map f)
        have h := TensorScalarExtension.Commutative.mixedProjectionFormulaHom_naturality
          α f (𝟙 U)
        simpa [R, F, U, ← Functor.map_comp, Category.assoc, rightUnitor_naturality] using
          congrArg (fun k => k ≫ R.map (ρ_ (F.obj N)).hom) h)
  let e' : MonoidalCategory.tensorRight (R.obj U) ≅ RingedSite.extendAlong α ⋙ R :=
    e ≪≫ Functor.isoWhiskerRight
      (TensorScalarExtension.canonicalIso (ringSheafMap α)
        (TensorScalarExtension.Commutative.source_mul_comm (R := O))
        (TensorScalarExtension.Commutative.target_mul_comm (R' := O'))) R
  have ht := ShortComplex.shortExact_of_iso (S.mapNatIso e')
    (tensorRight S hS (R.obj U))
  letI : Mono (R.map ((RingedSite.extendAlong α).map S.f)) := ht.mono_f
  letI : Mono ((RingedSite.extendAlong α).map S.f) := R.mono_of_mono_map inferInstance
  have hr := extendAlong_exact_epi α S hS
  exact { exact := hr.1, mono_f := ‹Mono ((RingedSite.extendAlong α).map S.f)›, epi_g := hr.2 }

end SheafOfModules.RingedSite.FlatQuotient
