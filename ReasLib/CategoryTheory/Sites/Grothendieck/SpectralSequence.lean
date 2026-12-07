module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
public import ReasLib.CategoryTheory.Homology.DoubleComplex.CoaugmentedResolution
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Pages
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Grothendieck.SectionsComplex
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment

/-!
# Čech–injective double complex on a fiberwise simplicial site

A cochain complex `I` of abelian sheaves on the total
fiberwise site determines the double complex `A^{p,q} = Γ(C_p, I^q_p)` whose
horizontal differentials are those of `fiberSectionsComplex`. The associated
first-page and abutment functors on `DerivedCategory.Plus` recover
`H^q(C_p, K_p)` and `H^n(C_total, K)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex ComplexShape DerivedCategory ZeroObject
open FilteredComplex.SpectralSequence.Realization
open scoped HomologicalComplex₂ Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The Čech cochain functor on abelian sheaves on the total fiberwise site preserves
zero morphisms. -/
instance fiberSectionsComplexFunctor_preservesZeroMorphisms :
    (fiberSectionsComplexFunctor F J).PreservesZeroMorphisms :=
  by
    constructor
    intro X Y
    dsimp [fiberSectionsComplexFunctor, fiberHomCosimplicialFunctor]
    ext n x
    simp [fiberSectionsComplexFunctor, fiberHomCosimplicialFunctor]
    rfl

/-- The Čech cochain functor on abelian sheaves on the total fiberwise site is additive. -/
instance fiberSectionsComplexFunctor_additive :
    (fiberSectionsComplexFunctor F J).Additive :=
  by
    constructor
    intro X Y f g
    dsimp [fiberSectionsComplexFunctor, fiberHomCosimplicialFunctor]
    ext n x
    change x ≫ (f + g) = x ≫ f + x ≫ g
    simp

/-- The ℕ-indexed cochain of vertical complexes `p ↦ (q ↦ Γ(C_p, I^q_p))`. -/
def fiberSectionsColumnsFunctor :
    CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ ⥤
      CochainComplex (CochainComplex AddCommGrpCat.{max u w} ℤ) ℕ :=
  (fiberSectionsComplexFunctor F J).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor _ (up ℤ) (up ℕ)

/-- The Čech–injective double complex functor, reindexed from nonnegative Čech degree. -/
def fiberSectionsBicomplexFunctor :
    CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ ⥤
      HomologicalComplex₂ AddCommGrpCat.{max u w} (up ℤ) (up ℤ) :=
  fiberSectionsColumnsFunctor F J ⋙
    HomologicalComplex₂.CoaugmentedResolution.bicomplexFunctor

/-- The double complex `A^{p,q} = Γ(C_p, I^q_p)` of a cochain complex of abelian sheaves. -/
def fiberSectionsBicomplex
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ) :
    HomologicalComplex₂ AddCommGrpCat.{max u w} (up ℤ) (up ℤ) :=
  (fiberSectionsBicomplexFunctor F J).obj I

/-- Nonnegative columns of `fiberSectionsBicomplex` recover stagewise global sections of `I`. -/
theorem fiberSectionsBicomplex_X_ofNat
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ)
    (p : ℕ) (q : ℤ) :
    ((fiberSectionsBicomplex F J I).X p).X q =
      (fiberSectionsComplex F J (I.X q)).X p :=
  by
    change
      (HomologicalComplex.extend.X ((fiberSectionsColumnsFunctor F J).obj I)
        (ComplexShape.embeddingUpNat.r (p : ℤ))).X q =
        (fiberSectionsComplex F J (I.X q)).X p
    have hp : ComplexShape.embeddingUpNat.r (p : ℤ) = some p := by
      exact ComplexShape.Embedding.r_eq_some _ rfl
    rw [hp]
    simp [ComplexShape.embeddingUpNat, HomologicalComplex.extend,
      HomologicalComplex.extend.X, fiberSectionsColumnsFunctor,
      fiberSectionsComplexFunctor, fiberSectionsComplex,
      fiberHomCosimplicialFunctor, fiberHomCosimplicial]

/-- Negative Čech columns of `fiberSectionsBicomplex` vanish. -/
theorem fiberSectionsBicomplex_isZero_of_neg
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ)
    {p : ℤ} (hp : p < 0) :
    IsZero ((fiberSectionsBicomplex F J I).X p) :=
  by
    change IsZero
      ((((fiberSectionsColumnsFunctor F J).obj I).extend ComplexShape.embeddingUpNat).X p)
    apply HomologicalComplex.isZero_extend_X
    intro i hi
    have hi' : (i : ℤ) = p := by
      simpa [ComplexShape.embeddingUpNat] using hi
    omega

/-- The functor `G ↦ Hom(ℤ, G)`, equivalently `Γ(C_total, G)` after Yoneda. -/
def fiberSectionsTotalFunctor :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max u w} :=
  preadditiveYoneda.flip.obj (op (constantIntegerSheaf (topology F J)))

/-- `fiberSectionsTotalFunctor` recovers `fiberSectionsTotal`. -/
theorem fiberSectionsTotalFunctor_obj
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberSectionsTotalFunctor F J).obj G = fiberSectionsTotal F J G :=
  rfl

/-- Global sections of the total fiberwise site, as a Hom functor, preserve zero morphisms. -/
instance fiberSectionsTotalFunctor_preservesZeroMorphisms :
    (fiberSectionsTotalFunctor F J).PreservesZeroMorphisms :=
  by
    dsimp [fiberSectionsTotalFunctor]
    infer_instance

/-- The coaugmentation source `Γ(C_total, I^•)` as a cochain complex. -/
def fiberSectionsTotalComplex
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ) :
    CochainComplex AddCommGrpCat.{max u w} ℤ :=
  ((fiberSectionsTotalFunctor F J).mapHomologicalComplex (up ℤ)).obj I

/-- The coaugmentation `Γ(C_total, I^•) ⟶` the zeroth column of the Čech bicomplex. -/
def fiberSectionsBicomplexCoaugmentation
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ) :
    fiberSectionsTotalComplex F J I ⟶
      ((fiberSectionsColumnsFunctor F J).obj I).X 0 where
  f q := fiberSectionsCoaugmentation F J (I.X q)
  comm' := by
    intro q q' h
    change
      (preadditiveYoneda.obj (I.X q)).map ((fiberAugmentation F J).f 0).op ≫
          (preadditiveYoneda.map (I.d q q')).app
            (op ((fiberLowerShriekConstant F J).obj (op ⦋0⦌))) =
        (preadditiveYoneda.map (I.d q q')).app
            (op (constantIntegerSheaf (topology F J))) ≫
          (preadditiveYoneda.obj (I.X q')).map ((fiberAugmentation F J).f 0).op
    exact (preadditiveYoneda.map (I.d q q')).naturality
      ((fiberAugmentation F J).f 0).op

/-- The coaugmentation is killed by the first Čech differential. -/
theorem fiberSectionsBicomplexCoaugmentation_comp_d
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ) :
    fiberSectionsBicomplexCoaugmentation F J I ≫
      ((fiberSectionsColumnsFunctor F J).obj I).d 0 1 = 0 :=
  by
    apply HomologicalComplex.hom_ext
    intro q
    change fiberSectionsCoaugmentation F J (I.X q) ≫
      (fiberSectionsComplex F J (I.X q)).d 0 1 = 0
    exact fiberSectionsCoaugmentation_comp_d F J (I.X q)

/-- Degree-`n` functor sending an abelian sheaf on `C_total` to `Γ(C_n, G_n)`. -/
def fiberSectionsStageGamma (n : ℕ) :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max u w} :=
  fiberSectionsComplexFunctor F J ⋙
    HomologicalComplex.eval AddCommGrpCat.{max u w} (up ℕ) n

/-- Stagewise global sections are additive. -/
instance fiberSectionsStageGamma_additive (n : ℕ) :
    (fiberSectionsStageGamma F J n).Additive :=
  by
    dsimp [fiberSectionsStageGamma]
    infer_instance

/-- The Čech differential as a natural transformation of stagewise global sections. -/
def fiberSectionsStageGamma_d (n : ℕ) :
    fiberSectionsStageGamma F J n ⟶ fiberSectionsStageGamma F J (n + 1) where
  app G := (fiberSectionsComplex F J G).d n (n + 1)
  naturality := by
    intro G H f
    change ((fiberSectionsComplexFunctor F J).map f).f n ≫
      (fiberSectionsComplex F J H).d n (n + 1) =
      (fiberSectionsComplex F J G).d n (n + 1) ≫
        ((fiberSectionsComplexFunctor F J).map f).f (n + 1)
    exact ((fiberSectionsComplexFunctor F J).map f).comm' n (n + 1) (by simp)

variable [∀ n : ℕ,
    (fiberSectionsStageGamma F J n).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}))]
variable [(fiberSectionsTotalFunctor F J).Additive]
variable [(fiberSectionsTotalFunctor F J).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}))]

/-- Nonnegative first-page target: `H^q` of the derived functor of `Γ(C_n, (-)_n)`. -/
def fiberPageOneFunctorNonneg (n : ℕ) (q : ℤ) :
    DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      AddCommGrpCat.{max u w} :=
  Functor.RightDerived.Bounded.functor (fiberSectionsStageGamma F J n) ⋙
    DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u w} q

/-- The Čech differential on nonnegative first-page functors. -/
def fiberPageOneDifferentialNonneg (n : ℕ) (q : ℤ) :
    fiberPageOneFunctorNonneg F J n q ⟶ fiberPageOneFunctorNonneg F J (n + 1) q :=
  whiskerRight
    (Functor.RightDerived.Bounded.map (fiberSectionsStageGamma_d F J n))
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u w} q)

/-- First-page target `K ↦ H^q(C_p, K_p)`, vanishing for `p < 0`. -/
def fiberPageOneFunctor (p q : ℤ) :
    DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      AddCommGrpCat.{max u w} :=
  if 0 ≤ p then fiberPageOneFunctorNonneg F J p.toNat q else
    (Functor.const
      (DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}))).obj
      (0 : AddCommGrpCat.{max u w})

/-- Nonnegative bidegrees of `fiberPageOneFunctor` recover `fiberPageOneFunctorNonneg`. -/
theorem fiberPageOneFunctor_eq_of_nonneg (p q : ℤ) (hp : 0 ≤ p) :
    fiberPageOneFunctor F J p q = fiberPageOneFunctorNonneg F J p.toNat q := by
  simp only [fiberPageOneFunctor, if_pos hp]

/-- The first-page differential `d₁^{p,q} : E₁^{p,q} ⟶ E₁^{p+1,q}`. -/
def fiberPageOneDifferential (p q : ℤ) :
    fiberPageOneFunctor F J p q ⟶ fiberPageOneFunctor F J (p + 1) q :=
  if hp : 0 ≤ p then
    eqToHom (fiberPageOneFunctor_eq_of_nonneg F J p q hp) ≫
      fiberPageOneDifferentialNonneg F J p.toNat q ≫
      eqToHom (congrArg (fiberPageOneFunctorNonneg F J · q)
        (by omega)).symm ≫
      eqToHom (fiberPageOneFunctor_eq_of_nonneg F J (p + 1) q
        (by omega)).symm
  else
    (0 : fiberPageOneFunctor F J p q ⟶ fiberPageOneFunctor F J (p + 1) q)

/-- First-page groups in negative Čech degree vanish. -/
theorem fiberPageOneFunctor_neg
    (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}))
    {p : ℤ} (hp : p < 0) (q : ℤ) :
    IsZero ((fiberPageOneFunctor F J p q).obj K) :=
  by
    simp only [fiberPageOneFunctor, if_neg (not_le_of_gt hp)]
    exact Limits.isZero_zero _

/-- Abutment functor `K ↦ H^n(C_total, K)`. -/
def fiberAbutmentFunctor (n : ℤ) :
    DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      AddCommGrpCat.{max u w} :=
  Functor.RightDerived.Bounded.functor (fiberSectionsTotalFunctor F J) ⋙
    DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u w} n

/-- Evaluation of `fiberAbutmentFunctor` is cohomology of `RΓ(C_total, -)`. -/
theorem fiberAbutmentFunctor_obj
    (n : ℤ)
    (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})) :
    (fiberAbutmentFunctor F J n).obj K =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u w} n).obj
        ((Functor.RightDerived.Bounded.functor
          (fiberSectionsTotalFunctor F J)).obj K) :=
  rfl

/-- For a bounded-below complex of injectives representing `K`, vertical homology of
`fiberSectionsBicomplex` recovers the first-page target. -/
theorem fiberPageOne_isomorphic_of_injectiveRepresentative
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ)
    (hI : CochainComplex.plus _ I) [∀ n, Injective (I.X n)]
    (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}))
    (hK : Nonempty
      (DerivedCategory.Plus.ι.obj K ≅ DerivedCategory.Q.obj I))
    (p q : ℤ) :
    IsIsomorphic
      (HomologicalComplex₂.First.PageOne.entry (fiberSectionsBicomplex F J I) p q)
      ((fiberPageOneFunctor F J p q).obj K) :=
  sorry

/-- The coaugmentation-to-total comparison is a quasi-isomorphism when every term of `I`
is injective. -/
theorem fiberSectionsToTotal_quasiIso
    [HasCountableCoproducts AddCommGrpCat.{max u w}]
    [CountableAB4 AddCommGrpCat.{max u w}]
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ)
    [∀ n, Injective (I.X n)] :
    QuasiIso
      (HomologicalComplex₂.CoaugmentedResolution.ToTotal.map
        ((fiberSectionsColumnsFunctor F J).obj I)
        (fiberSectionsBicomplexCoaugmentation F J I)
        (fiberSectionsBicomplexCoaugmentation_comp_d F J I)) := by
  -- Sheafification commutes with restriction to every fiber, so left exactness
  -- on the fibers supplies the total-site hypothesis of the row-exactness lemma.
  letI : HasSheafify (topology F J) (Type w) := by
    refine ⟨inferInstance, ?_⟩
    change PreservesFiniteLimits (presheafToSheaf (topology F J) (Type w))
    constructor
    intro D _ _
    constructor
    intro X
    constructor
    intro c hc
    constructor
    apply isLimitOfReflects (sheafToPresheaf (topology F J) (Type w))
    apply evaluationJointlyReflectsLimits
    rintro ⟨⟨n, x⟩⟩
    let T := presheafToSheaf (topology F J) (Type w)
    let R := (ι F n).sheafPushforwardContinuous (Type w)
      (J n).toGrothendieck (topology F J)
    let e := (ι F n).pushforwardContinuousSheafificationCompatibility
      (Type w) (J n).toGrothendieck (topology F J)
    haveI : PreservesFiniteLimits (T ⋙ R) := preservesFiniteLimits_of_natIso e
    exact isLimitOfPreserves
      ((T ⋙ R) ⋙ sheafToPresheaf (J n).toGrothendieck (Type w) ⋙
        (evaluation (F.obj n)ᵒᵖ (Type w)).obj (op x)) hc
  let A := (fiberSectionsColumnsFunctor F J).obj I
  let e := fiberSectionsBicomplexCoaugmentation F J I
  have hmono : ∀ q : ℤ, Mono (e.f q) := by
    intro q
    let E := fiberSectionsExtended F J (I.X q)
    have hE := fiberSectionsExtended_acyclic_of_injective F J (I.X q) (-1)
    have h := (E.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).mp hE
    exact ((E.sc' (-2) (-1) 0).exact_iff_mono (by rfl)).mp h
  letI : Mono e := HomologicalComplex.mono_of_mono_f e hmono
  apply HomologicalComplex₂.CoaugmentedResolution.ToTotal.quasiIso_of_exact A e
    (fiberSectionsBicomplexCoaugmentation_comp_d F J I)
  · apply (HomologicalComplex.exact_iff_degreewise_exact _).mpr
    intro q
    let E := fiberSectionsExtended F J (I.X q)
    exact (E.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp
      (fiberSectionsExtended_acyclic_of_injective F J (I.X q) 0)
  · intro n
    apply (A.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).mpr
    apply (HomologicalComplex.exact_iff_degreewise_exact _).mpr
    intro q
    let E := fiberSectionsExtended F J (I.X q)
    exact (E.exactAt_iff' (n : ℤ) (n + 1 : ℕ) (n + 2 : ℕ)
      (by simp) (by simp; omega)).mp
      (fiberSectionsExtended_acyclic_of_injective F J (I.X q) (n + 1 : ℕ))

/-- The stage-cohomology spectral sequences can be chosen simultaneously for all
bounded-below derived abelian sheaves, with natural first-page comparisons and
maps preserving identities and composition on spectral sequences. -/
theorem spectralSequence_functorial
    [EnoughInjectives (Sheaf (topology F J) AddCommGrpCat.{w})] :
    ∃ (S : ∀ K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}),
        WithAbutment (fun n ↦ fiberAbutmentFunctor F J n) K)
      (pageOneIso : ∀ (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})) (p q : ℤ),
        ((S K).sequence.page 1).X (p, q) ≅ (fiberPageOneFunctor F J p q).obj K)
      (m : ∀ {K L : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})} (f : K ⟶ L),
        WithAbutment.Map (fun n ↦ fiberAbutmentFunctor F J n) f (S K) (S L)),
      (∀ (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})) (p q : ℤ),
        (pageOneIso K p q).hom ≫ (fiberPageOneDifferential F J p q).app K =
          ((S K).sequence.page 1).d (p, q) (p + 1, q) ≫
            (pageOneIso K (p + 1) q).hom) ∧
      (∀ {K L : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})} (f : K ⟶ L) (p q : ℤ),
        ((m f).sequenceMap.hom 1).f (p, q) ≫ (pageOneIso L p q).hom =
          (pageOneIso K p q).hom ≫ (fiberPageOneFunctor F J p q).map f) ∧
      (∀ K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}),
        (m (𝟙 K)).sequenceMap = 𝟙 (S K).sequence) ∧
      (∀ {K L M : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})} (f : K ⟶ L) (g : L ⟶ M),
        (m (f ≫ g)).sequenceMap = (m f).sequenceMap ≫ (m g).sequenceMap) :=
  sorry

/-- Bounded-below derived abelian sheaves on a total simplicial site have a
convergent spectral sequence with stage cohomology on the first page and the
canonical alternating-coface differential. -/
theorem exists_spectralSequence
    [EnoughInjectives (Sheaf (topology F J) AddCommGrpCat.{w})]
    (K : DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w})) :
    ∃ (S : WithAbutment (fun n ↦ fiberAbutmentFunctor F J n) K)
      (pageOneIso : ∀ p q : ℤ,
        (S.sequence.page 1).X (p, q) ≅
          (fiberPageOneFunctor F J p q).obj K),
      ∀ p q : ℤ,
        (pageOneIso p q).hom ≫ (fiberPageOneDifferential F J p q).app K =
          (S.sequence.page 1).d (p, q) (p + 1, q) ≫
            (pageOneIso (p + 1) q).hom :=
  by
    obtain ⟨S, pageOneIso, _, hdiff, _⟩ := spectralSequence_functorial F J
    exact ⟨S K, pageOneIso K, hdiff K⟩

end CategoryTheory.Grothendieck
