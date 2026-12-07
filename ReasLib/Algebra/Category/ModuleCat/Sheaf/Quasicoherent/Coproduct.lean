module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant coproducts of quasicoherent modules

An arbitrary constant coproduct uses one common presentation cover. This is the coproduct
closure needed when a colimit-preserving functor transports free module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

section Free

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- Flatten the two indices of a constant coproduct of free module sheaves.
Both maps are the coproduct desc maps on the indicated generators. -/
def freeCoproductConstIso (I K : Type w) :
    free (R := R) (I × K) ≅ ∐ fun _ : I ↦ free (R := R) K where
  hom := Sigma.desc (fun ik : I × K ↦
    ιFree ik.2 ≫ Sigma.ι (fun _ : I ↦ free (R := R) K) ik.1)
  inv := Sigma.desc (fun i : I ↦ Sigma.desc (fun k : K ↦ ιFree (R := R) (i, k)))
  hom_inv_id := by
    apply Sigma.hom_ext
    rintro ⟨i, k⟩
    simp only [ιFree, free, Category.assoc, Sigma.ι_desc, Sigma.ι_desc_assoc,
      Category.comp_id]
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro k
    simp only [ιFree, free, Sigma.ι_desc, Sigma.ι_desc_assoc,
      Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem ιFree_freeCoproductConstIso_hom (I K : Type w) (i : I) (k : K) :
    ιFree (i, k) ≫ (freeCoproductConstIso (R := R) I K).hom =
      ιFree k ≫ Sigma.ι (fun _ : I ↦ free (R := R) K) i := by
  simp only [freeCoproductConstIso, ιFree, free, Sigma.ι_desc]

end Free

section Presentation

variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- Take the coproduct of one supplied global presentation, with generator and
relation indices `I × P.generators.I` and `I × P.relations.I`. -/
def Presentation.coproductConst {M : SheafOfModules.{w} R}
    (P : M.Presentation) (I : Type w) : (∐ fun _ : I ↦ M).Presentation := by
  let r := P.relations.π ≫ kernel.ι P.generators.π
  let f : (∐ fun _ : I ↦ free (R := R) P.relations.I) ⟶
      (∐ fun _ : I ↦ free (R := R) P.generators.I) :=
    Limits.Sigma.map (fun _ : I ↦ r)
  let g : (∐ fun _ : I ↦ free (R := R) P.generators.I) ⟶ (∐ fun _ : I ↦ M) :=
    Limits.Sigma.map (fun _ : I ↦ P.generators.π)
  have hfg : f ≫ g = 0 := by
    apply Sigma.hom_ext
    intro i
    simp [f, g, r, Category.assoc]
  let desc {N : SheafOfModules.{w} R}
      (s : (∐ fun _ : I ↦ free (R := R) P.generators.I) ⟶ N)
      (hs : f ≫ s = 0) : (∐ fun _ : I ↦ M) ⟶ N :=
    Sigma.desc (fun i : I ↦ P.isColimit.desc
      (CokernelCofork.ofπ
        (Sigma.ι (fun _ : I ↦ free (R := R) P.generators.I) i ≫ s) (by
        have h := congrArg
          (fun t ↦ Sigma.ι (fun _ : I ↦ free (R := R) P.relations.I) i ≫ t) hs
        simpa [f, r, Category.assoc] using h)))
  let hc : IsColimit (CokernelCofork.ofπ g hfg) :=
    CokernelCofork.IsColimit.ofπ g hfg (fun s hs ↦ desc s hs)
      (by
        intro N s hs
        apply Sigma.hom_ext
        intro i
        simp only [g, desc, Sigma.ι_map_assoc, Sigma.ι_desc]
        exact P.isColimit.fac _ WalkingParallelPair.one)
      (by
        intro N s hs m hm
        apply Sigma.hom_ext
        intro i
        apply Cofork.IsColimit.hom_ext P.isColimit
        change P.generators.π ≫ (Sigma.ι (fun _ : I ↦ M) i ≫ m) =
          P.generators.π ≫ (Sigma.ι (fun _ : I ↦ M) i ≫ desc s hs)
        trans Sigma.ι (fun _ : I ↦ free (R := R) P.generators.I) i ≫ s
        · have h := congrArg
            (fun t ↦ Sigma.ι (fun _ : I ↦ free (R := R) P.generators.I) i ≫ t) hm
          simpa [g, Category.assoc] using h
        · rw [Sigma.ι_desc]
          exact (P.isColimit.fac
            (CokernelCofork.ofπ
              (Sigma.ι (fun _ : I ↦ free (R := R) P.generators.I) i ≫ s) (by
              have h := congrArg
                (fun t ↦ Sigma.ι (fun _ : I ↦ free (R := R) P.relations.I) i ≫ t) hs
              simpa [f, r, Category.assoc] using h))
            WalkingParallelPair.one).symm)
  let e₁ := freeCoproductConstIso (R := R) I P.relations.I
  let e₀ := freeCoproductConstIso (R := R) I P.generators.I
  let f' : free (R := R) (I × P.relations.I) ⟶ free (R := R) (I × P.generators.I) :=
    e₁.hom ≫ f ≫ e₀.inv
  exact presentationOfIsCokernelFree (ι := I × P.relations.I) (σ := I × P.generators.I)
    f' (e₀.hom ≫ g)
    (by simp [f', Category.assoc, hfg])
    (CokernelCofork.isColimitOfIsColimitOfIff hc f' e₀ (by
      intro N φ
      constructor
      · intro h
        simp [f', Category.assoc, h]
      · intro h
        rw [← cancel_epi e₁.hom]
        simpa [f', Category.assoc] using h))

@[simp]
theorem Presentation.coproductConst_generators_I {M : SheafOfModules.{w} R}
    (P : M.Presentation) (I : Type w) :
    (P.coproductConst I).generators.I = (I × P.generators.I) := rfl

@[simp]
theorem Presentation.coproductConst_relations_I {M : SheafOfModules.{w} R}
    (P : M.Presentation) (I : Type w) :
    (P.coproductConst I).relations.I = (I × P.relations.I) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem Presentation.coproductConst_generators_π {M : SheafOfModules.{w} R}
    (P : M.Presentation) (I : Type w) :
    (P.coproductConst I).generators.π =
      (freeCoproductConstIso (R := R) I P.generators.I).hom ≫
        Limits.Sigma.map (fun _ : I ↦ P.generators.π) := by
  simp only [Presentation.coproductConst, presentationOfIsCokernelFree,
    generatorsOfIsCokernelFree_π]

end Presentation

namespace IsQuasicoherent

variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A coproduct of a constant family of quasicoherent module sheaves is quasicoherent. -/
@[stacks 01C3 "constant coproduct"]
instance coproductConst (I : Type w) (M : SheafOfModules.{w} R)
    [M.IsQuasicoherent] :
    (∐ fun _ : I ↦ M).IsQuasicoherent := by
  letI (U : C) : HasSheafify (J.over U) AddCommGrpCat.{w} :=
    PullbackExactness.hasSheafify_of_weak (J.over U)
  obtain ⟨q⟩ := IsQuasicoherent.nonempty_quasicoherentData (M := M)
  refine ⟨⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i ↦ ?_
  }⟩⟩
  let F := overFunctor R (q.X i)
  letI : PreservesColimitsOfSize.{w, w} F :=
    ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
      (Over.forget (q.X i)) (𝟙 (R.over (q.X i)))
  exact ((q.presentation i).coproductConst I).ofIsIso
    (PreservesCoproduct.iso F (fun _ : I ↦ M)).inv

end IsQuasicoherent

end SheafOfModules
