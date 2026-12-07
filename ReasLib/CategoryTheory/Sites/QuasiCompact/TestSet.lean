module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.EnoughObjects.Presentation
public import ReasLib.CategoryTheory.Sites.FiniteRefinement
public import ReasLib.CategoryTheory.Sites.FilteredColimit.GlobalSections
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Coproduct
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Representable
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover

/-!
# Quasi-compact test sets from representable sheaves

This file collects reusable finite-basis hypotheses producing a quasi-compact
test set of sheaves. The underlying coproduct is owned by the general
`sheafifiedRepresentableCoproduct` API; finiteness remains a property of the
families selected by this test-set construction.
-/

@[expose] public section

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet

open Limits Sheaf SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]

/-- A sheaf is, up to isomorphism, a finite coproduct of sheafified
representables indexed by objects of `B`. -/
def isFiniteRepresentableCoproduct (B : Set C)
    (F : Sheaf J (Type (max u v))) : Prop :=
  ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
    (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
      Nonempty (F ≅ J.sheafifiedRepresentableCoproduct 𝒰)

/-- The isomorphism-stable collection of finite coproducts of sheafified
representables indexed by `B`. -/
def finiteRepresentableCoproducts (B : Set C) :
    Set (Sheaf J (Type (max u v))) :=
  {F | isFiniteRepresentableCoproduct J B F}

/-- Membership in `finiteRepresentableCoproducts` is its defining finite
representable-coproduct property. -/
theorem mem_finiteRepresentableCoproducts_iff (B : Set C)
    (F : Sheaf J (Type (max u v))) :
    F ∈ finiteRepresentableCoproducts J B ↔
      isFiniteRepresentableCoproduct J B F := by
  rfl

/-- A basis whose finite representable coproducts test locally surjective maps
to the terminal sheaf and whose pairwise representable products are
quasi-compact. -/
class SurjectiveBasis (B : Set C) : Prop where
  /-- Locally surjective maps to the terminal sheaf admit a locally surjective
  map from a finite representable coproduct indexed by `B`. -/
  surjective_to_terminal {F : Sheaf J (Type (max u v))}
      (hF : Sheaf.IsLocallySurjective (terminal.from F)) :
      ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
        (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
          ∃ κ : J.sheafifiedRepresentableCoproduct 𝒰 ⟶ F,
            Sheaf.IsLocallySurjective (κ ≫ terminal.from F)
  /-- Pairwise products of representables indexed by `B` are quasi-compact. -/
  product_quasiCompact {U V : C} (hU : U ∈ B) (hV : V ∈ B) :
    ((J.sheafifiedRepresentable U) ⨯
      (J.sheafifiedRepresentable V)).IsQuasiCompactObject

/-- The source-semantic clauses of a surjective basis. -/
theorem SurjectiveBasis.spec (B : Set C) [SurjectiveBasis J B] :
    (∀ {F : Sheaf J (Type (max u v))},
      Sheaf.IsLocallySurjective (terminal.from F) →
        ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
          (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
            ∃ κ : J.sheafifiedRepresentableCoproduct 𝒰 ⟶ F,
              Sheaf.IsLocallySurjective (κ ≫ terminal.from F)) ∧
      (∀ {U V : C}, U ∈ B → V ∈ B →
        ((J.sheafifiedRepresentable U) ⨯
          (J.sheafifiedRepresentable V)).IsQuasiCompactObject) := by
  exact ⟨fun hF ↦ SurjectiveBasis.surjective_to_terminal hF,
    fun hU hV ↦ SurjectiveBasis.product_quasiCompact hU hV⟩

/-- A basis with a finite terminal cover, finite refinements by basis objects,
and finite product covers by basis objects. -/
class RefiningBasis (B : Set C) : Prop where
  /-- The terminal sheaf has a locally surjective finite representable cover
  indexed by `B`. -/
  terminal_surjection :
    ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
      (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
        Sheaf.IsLocallySurjective
          (terminal.from (J.sheafifiedRepresentableCoproduct 𝒰))
  /-- Every cover of a basis object has a finite refinement by basis objects. -/
  cover_refinement {U : C} (hU : U ∈ B)
      (𝒰 : SemiRepresentableFamily.Over.{max u v} U) (h𝒰 : 𝒰.toSieve ∈ J U) :
      ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} U, ∃ _ : Finite 𝒱.index,
        ∃ _ : 𝒱 ⟶ 𝒰, 𝒱.toSieve ∈ J U ∧
          ∀ j : 𝒱.index, (𝒱.obj j).left ∈ B
  /-- Pairwise products of basis representables have finite locally surjective
  covers by basis representables. -/
  product_surjection {U V : C} (hU : U ∈ B) (hV : V ∈ B) :
    ∃ 𝒱 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒱.index,
      ∃ f : ∀ i : 𝒱.index, 𝒱.obj i ⟶ U,
        ∃ g : ∀ i : 𝒱.index, 𝒱.obj i ⟶ V,
          (∀ i : 𝒱.index, 𝒱.obj i ∈ B) ∧
            Sheaf.IsLocallySurjective
              (prod.lift
                (Limits.Sigma.desc
                  (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (f i)))
                (Limits.Sigma.desc
                  (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (g i))))

/-- The source-semantic clauses of a refining basis. -/
theorem RefiningBasis.spec (B : Set C) [RefiningBasis J B] :
    (∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
      (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
        Sheaf.IsLocallySurjective
          (terminal.from (J.sheafifiedRepresentableCoproduct 𝒰))) ∧
      (∀ {U : C}, U ∈ B →
        ∀ (𝒰 : SemiRepresentableFamily.Over.{max u v} U), 𝒰.toSieve ∈ J U →
          ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} U, ∃ _ : Finite 𝒱.index,
            ∃ _ : 𝒱 ⟶ 𝒰, 𝒱.toSieve ∈ J U ∧
              ∀ j : 𝒱.index, (𝒱.obj j).left ∈ B) ∧
      (∀ {U V : C}, U ∈ B → V ∈ B →
        ∃ 𝒱 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒱.index,
          ∃ f : ∀ i : 𝒱.index, 𝒱.obj i ⟶ U,
            ∃ g : ∀ i : 𝒱.index, 𝒱.obj i ⟶ V,
              (∀ i : 𝒱.index, 𝒱.obj i ∈ B) ∧
                Sheaf.IsLocallySurjective
                  (prod.lift
                    (Limits.Sigma.desc
                      (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (f i)))
                    (Limits.Sigma.desc
                      (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (g i))))) := by
  exact ⟨RefiningBasis.terminal_surjection,
    fun hU 𝒰 h𝒰 ↦ RefiningBasis.cover_refinement hU 𝒰 h𝒰,
    fun hU hV ↦ RefiningBasis.product_surjection hU hV⟩

/-- Products of sheafified representables of quasi-compact site objects are
quasi-compact in the sheaf category. -/
class QuasiCompactRepresentableProducts : Prop where
  /-- Quasi-compactness of pairwise products of quasi-compact representables. -/
  product_quasiCompact {U V : C}
      (hU : J.QuasiCompactObject U) (hV : J.QuasiCompactObject V) :
      ((J.sheafifiedRepresentable U) ⨯
        (J.sheafifiedRepresentable V)).IsQuasiCompactObject

/-- A quasi-compact terminal sheaf, enough quasi-compact site objects, and
quasi-compact pairwise representable products. -/
class GeneratorHypotheses : Prop where
  /-- The terminal sheaf is quasi-compact. -/
  topos_quasiCompact :
    (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject
  /-- Quasi-compact objects cover the site. -/
  enough_quasiCompactObjects :
    J.HasEnoughObjectsWithProperty J.QuasiCompactObject
  /-- Products of quasi-compact representables are quasi-compact. -/
  quasiCompactRepresentableProducts :
    QuasiCompactRepresentableProducts J

/-- The source-semantic clauses of the quasi-compact generator hypothesis. -/
theorem GeneratorHypotheses.spec [GeneratorHypotheses J] :
    (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject ∧
      J.HasEnoughObjectsWithProperty J.QuasiCompactObject ∧
        QuasiCompactRepresentableProducts J := by
  exact ⟨GeneratorHypotheses.topos_quasiCompact,
    GeneratorHypotheses.enough_quasiCompactObjects,
    GeneratorHypotheses.quasiCompactRepresentableProducts⟩

private theorem representableHomEquiv_comp
    {F G : Sheaf J (Type (max u v))} {U : C}
    (a : J.sheafifiedRepresentable U ⟶ F) (b : F ⟶ G) :
    J.sheafifiedRepresentableHomEquiv G U (a ≫ b) =
      b.hom.app (Opposite.op U) (J.sheafifiedRepresentableHomEquiv F U a) := by
  change uliftYonedaEquiv
    ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _ (a ≫ b)) = _
  rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_right]
  exact uliftYonedaEquiv_comp _ _

private theorem product_section_ext
    (X Y : Sheaf J (Type (max u v))) {U : C}
    {s t : (X ⨯ Y).obj.obj (Opposite.op U)}
    (h₁ : (prod.fst : X ⨯ Y ⟶ X).hom.app _ s = (prod.fst : X ⨯ Y ⟶ X).hom.app _ t)
    (h₂ : (prod.snd : X ⨯ Y ⟶ Y).hom.app _ s = (prod.snd : X ⨯ Y ⟶ Y).hom.app _ t) :
    s = t := by
  suffices (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm s =
      (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm t from
    (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm.injective this
  apply prod.hom_ext
  · apply (J.sheafifiedRepresentableHomEquiv X U).injective
    simpa only [representableHomEquiv_comp, Equiv.apply_symm_apply] using h₁
  · apply (J.sheafifiedRepresentableHomEquiv Y U).injective
    simpa only [representableHomEquiv_comp, Equiv.apply_symm_apply] using h₂

set_option backward.isDefEq.respectTransparency false in
private theorem sigma_product_surjection
    {α β : Type (max u v)} (X : α → Sheaf J (Type (max u v)))
    (Y : β → Sheaf J (Type (max u v))) :
    Sheaf.IsLocallySurjective (Sigma.desc fun p : α × β ↦
      prod.map (Sigma.ι X p.1) (Sigma.ι Y p.2)) := by
  let A := ∐ X
  let B := ∐ Y
  let Z := fun p : α × β ↦ X p.1 ⨯ Y p.2
  let m := fun p : α × β ↦ prod.map (Sigma.ι X p.1) (Sigma.ι Y p.2)
  let qX := Sigma.desc fun i ↦ (Sigma.ι X i).hom
  let qY := Sigma.desc fun i ↦ (Sigma.ι Y i).hom
  have hX : Presheaf.IsLocallySurjective J qX := by
    apply (Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf X (Sigma.ι X)).1
    have he : Sigma.desc (Sigma.ι X) = 𝟙 A := by
      dsimp only [A]
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc, Category.comp_id]
    rw [he]
    infer_instance
  have hY : Presheaf.IsLocallySurjective J qY := by
    apply (Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf Y (Sigma.ι Y)).1
    have he : Sigma.desc (Sigma.ι Y) = 𝟙 B := by
      dsimp only [B]
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc, Category.comp_id]
    rw [he]
    infer_instance
  letI := hX
  letI := hY
  rw [Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf]
  constructor
  intro U s
  let sx := (prod.fst : A ⨯ B ⟶ A).hom.app _ s
  let sy := (prod.snd : A ⨯ B ⟶ B).hom.app _ s
  refine J.superset_covering ?_ (J.intersection_covering
    (Presheaf.imageSieve_mem J qX sx) (Presheaf.imageSieve_mem J qY sy))
  intro V φ hφ
  obtain ⟨tx, htx⟩ := hφ.1
  obtain ⟨ty, hty⟩ := hφ.2
  let E := (evaluation Cᵒᵖ (Type (max u v))).obj (Opposite.op V)
  obtain ⟨i, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (X i).obj)) tx
  obtain ⟨j, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (Y i).obj)) ty
  have hx' : (Sigma.ι X i).hom.app _ x = A.obj.map φ.op sx := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (Sigma.ι X i).hom) i) _) x
    rw [NatTrans.comp_app, types_comp_apply] at h
    exact h.symm.trans (congrArg (qX.app _) hx |>.trans htx)
  have hy' : (Sigma.ι Y j).hom.app _ y = B.obj.map φ.op sy := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (Sigma.ι Y i).hom) j) _) y
    rw [NatTrans.comp_app, types_comp_apply] at h
    exact h.symm.trans (congrArg (qY.app _) hy |>.trans hty)
  let a := (J.sheafifiedRepresentableHomEquiv (X i) V).symm x
  let b := (J.sheafifiedRepresentableHomEquiv (Y j) V).symm y
  let z := J.sheafifiedRepresentableHomEquiv (X i ⨯ Y j) V (prod.lift a b)
  have hz₁ : (prod.fst : X i ⨯ Y j ⟶ X i).hom.app _ z = x := by
    rw [← representableHomEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
  have hz₂ : (prod.snd : X i ⨯ Y j ⟶ Y j).hom.app _ z = y := by
    rw [← representableHomEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]
  have hz : (m (i, j)).hom.app _ z = (A ⨯ B).obj.map φ.op s := by
    apply product_section_ext J A B
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun f : X i ⨯ Y j ⟶ A ↦ f.hom)
          (prod.map_fst (Sigma.ι X i) (Sigma.ι Y j))) _) z
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        types_comp_apply] at h
      exact h.trans ((congrArg ((Sigma.ι X i).hom.app _) hz₁).trans
        (hx'.trans ((prod.fst : A ⨯ B ⟶ A).hom.naturality_apply φ.op s).symm))
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun f : X i ⨯ Y j ⟶ B ↦ f.hom)
          (prod.map_snd (Sigma.ι X i) (Sigma.ι Y j))) _) z
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        types_comp_apply] at h
      exact h.trans ((congrArg ((Sigma.ι Y j).hom.app _) hz₂).trans
        (hy'.trans ((prod.snd : A ⨯ B ⟶ B).hom.naturality_apply φ.op s).symm))
  refine ⟨(Sigma.ι (fun p ↦ (Z p).obj) (i, j)).app _ z, ?_⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc (fun p ↦ (m p).hom) (i, j)) _) z
  rw [NatTrans.comp_app, types_comp_apply] at h
  exact h.trans hz

/-- A surjective basis produces a quasi-compact test set of finite
representable coproducts. -/
theorem SurjectiveBasis.isQuasiCompactTestSet
    (B : Set C) [SurjectiveBasis J B] :
    IsQuasiCompactTestSet J (finiteRepresentableCoproducts J B) := by
  classical
  constructor
  · intro F hF
    obtain ⟨𝒰, hfin, hB, κ, hκ⟩ :=
      SurjectiveBasis.surjective_to_terminal (J := J) (B := B) (F := F) hF
    exact ⟨J.sheafifiedRepresentableCoproduct 𝒰,
      ⟨𝒰, hfin, hB, ⟨Iso.refl _⟩⟩, κ, hκ⟩
  · intro K hK
    obtain ⟨𝒰, hfin, hB, ⟨e⟩⟩ := hK
    letI := hfin
    let X := fun i : 𝒰.index ↦ J.sheafifiedRepresentable (𝒰.obj i)
    have hq : (∐ fun p : 𝒰.index × 𝒰.index ↦ X p.1 ⨯ X p.2).IsQuasiCompactObject := by
      apply Sheaf.IsQuasiCompactObject.finiteCoproduct
      intro p
      exact SurjectiveBasis.product_quasiCompact (hB p.1) (hB p.2)
    let m : (∐ fun p : 𝒰.index × 𝒰.index ↦ X p.1 ⨯ X p.2) ⟶
        (∐ X) ⨯ (∐ X) :=
      Sigma.desc fun p ↦ prod.map (Sigma.ι X p.1) (Sigma.ι X p.2)
    have hm : Sheaf.IsLocallySurjective m := sigma_product_surjection J X X
    let n := prod.map e.inv e.inv
    have hn : Sheaf.IsLocallySurjective n := by
      apply (Sheaf.isLocallySurjective_iff_epi _).2
      infer_instance
    letI : Sheaf.IsLocallySurjective m := hm
    letI : Sheaf.IsLocallySurjective n := hn
    have hmid := Sheaf.IsQuasiCompactObject.of_locallySurjective m hm hq
    exact Sheaf.IsQuasiCompactObject.of_locallySurjective n hn hmid

/-- Each object of a refining basis has the finite-refinement property. -/
theorem RefiningBasis.finiteRefinement
    {B : Set C} [RefiningBasis J B] {U : C} (hU : U ∈ B) :
    HasFiniteRefinement J U := by
  constructor
  intro R hR
  let S : J.Cover U := ⟨Sieve.generate R, hR⟩
  let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
    ofArrows (fun r : S.Arrow ↦ r.Y) (fun r ↦ r.f)
  have h𝒰 : 𝒰.toSieve ∈ J U := by
    apply J.superset_covering _ hR
    intro V f hf
    exact Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : S.Arrow)
  obtain ⟨𝒱, hfin, φ, h𝒱, _⟩ := RefiningBasis.cover_refinement hU 𝒰 h𝒰
  refine ⟨𝒱, hfin, h𝒱, (Sieve.generate_le_iff _ _).2 ?_⟩
  rintro _ _ ⟨i⟩
  have h := (Sieve.generate R).downward_closed (φ.f i).hf (φ.φ i).left
  change (Sieve.generate R) ((φ.φ i).left ≫ (𝒰.obj (φ.f i)).hom) at h
  rwa [(φ.φ i).w] at h

/-- A refining basis produces a quasi-compact test set of finite
representable coproducts. -/
theorem RefiningBasis.isQuasiCompactTestSet
    (B : Set C) [RefiningBasis J B] :
    IsQuasiCompactTestSet J (finiteRepresentableCoproducts J B) := sorry

/-- Quasi-compact generators and quasi-compact pairwise representable products
produce the surjective-basis hypothesis for all quasi-compact objects. -/
theorem surjectiveBasis_of_generators
    (hTopos : (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject)
    (hEnough : J.HasEnoughObjectsWithProperty J.QuasiCompactObject)
    [QuasiCompactRepresentableProducts J] :
    SurjectiveBasis J {U | J.QuasiCompactObject U} := sorry

/-- Quasi-compact generators produce a quasi-compact test set of finite
representable coproducts. -/
theorem isQuasiCompactTestSet_of_generators
    (hTopos : (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject)
    (hEnough : J.HasEnoughObjectsWithProperty J.QuasiCompactObject)
    [QuasiCompactRepresentableProducts J] :
    IsQuasiCompactTestSet J
      (finiteRepresentableCoproducts J {U | J.QuasiCompactObject U}) := by
  letI := surjectiveBasis_of_generators J hTopos hEnough
  exact SurjectiveBasis.isQuasiCompactTestSet J _

/-- Remark 7.17.9 (0GMS): any of the standard finite-basis or
quasi-compact-generator packages supplies a quasi-compact test set. -/
@[stacks 0GMS]
theorem exists_of_cases
    (h_cases :
      (∃ B : Set C, SurjectiveBasis J B) ∨
        (∃ B : Set C, RefiningBasis J B) ∨ GeneratorHypotheses J) :
    ∃ S : Set (Sheaf J (Type (max u v))), IsQuasiCompactTestSet J S := by
  rcases h_cases with ⟨B, hB⟩ | ⟨B, hB⟩ | hG
  · letI := hB
    exact ⟨finiteRepresentableCoproducts J B, SurjectiveBasis.isQuasiCompactTestSet J B⟩
  · letI := hB
    exact ⟨finiteRepresentableCoproducts J B, RefiningBasis.isQuasiCompactTestSet J B⟩
  · letI := hG.quasiCompactRepresentableProducts
    exact ⟨finiteRepresentableCoproducts J {U | J.QuasiCompactObject U},
      isQuasiCompactTestSet_of_generators J hG.topos_quasiCompact
        hG.enough_quasiCompactObjects⟩

/-- Package the three source cases as the typeclass-friendly global-sections
test-set hypothesis. -/
theorem hasTestSet_of_cases
    (h_cases :
      (∃ B : Set C, SurjectiveBasis J B) ∨
        (∃ B : Set C, RefiningBasis J B) ∨ GeneratorHypotheses J) :
    QuasiCompact.HasTestSet J := by
  exact ⟨exists_of_cases J h_cases⟩

end CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet
