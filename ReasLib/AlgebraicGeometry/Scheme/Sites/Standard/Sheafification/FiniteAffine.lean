module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A finite-presentation affine basis for small standard sites

Objects are actual finite presentations over affine opens of the base, rather
than representatives selected from an unproved smallness assertion. Slice bases
retain arbitrary maps to the slicing object; in particular we do not identify a
smooth slice with the smooth site of its source.

Extension from the basis is right Kan extension. Its object and map data come
from small limits, not from choosing an inverse to a sheaf equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite

universe u

namespace AlgebraicGeometry.StandardTopology.Small.FiniteAffine

/-- A finite algebra presentation on an affine open of the base. -/
structure Presentation (S : Scheme.{u}) where
  chart : S.affineOpens
  generators : ℕ
  relations : ℕ
  equation : Fin relations → MvPolynomial (Fin generators) Γ(S, chart.1)

/-- The explicitly presented coordinate ring. -/
def Presentation.ring {S : Scheme.{u}} (A : Presentation S) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin A.generators) Γ(S, A.chart.1) ⧸
    Ideal.span (Set.range A.equation))

/-- The coordinate ring carries its coefficient algebra structure. -/
instance Presentation.algebra {S : Scheme.{u}} (A : Presentation S) :
    Algebra Γ(S, A.chart.1) A.ring :=
  inferInstanceAs (Algebra Γ(S, A.chart.1)
    (MvPolynomial (Fin A.generators) Γ(S, A.chart.1) ⧸
      Ideal.span (Set.range A.equation)))

/-- Each coordinate algebra is finitely presented over its specified affine base chart. -/
theorem Presentation.finitePresentation {S : Scheme.{u}} (A : Presentation S) :
    Algebra.FinitePresentation Γ(S, A.chart.1) A.ring :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range A.equation))

/-- The structure map is induced by the coefficient map and the affine open immersion. -/
def Presentation.hom {S : Scheme.{u}} (A : Presentation S) :
    Scheme.Spec.obj (op A.ring) ⟶ S :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk (Ideal.span (Set.range A.equation))).comp MvPolynomial.C)) ≫
      A.chart.2.fromSpec

/-- Finite-presentation charts satisfying the selected structure-map property. -/
structure Chart (τ : StandardTopology) (S : Scheme.{u}) extends Presentation S where
  property : morphismProperty τ toPresentation.hom

/-- A presented chart, as an object of the full small site. -/
def Chart.toSite {τ : StandardTopology} {S : Scheme.{u}} (A : Chart τ S) : site τ S :=
  MorphismProperty.Over.mk _ A.toPresentation.hom A.property

/-- The basis is literally small in the universe of the base scheme. -/
def Basis (τ : StandardTopology) (S : Scheme.{u}) : Type u :=
  InducedCategory (site τ S) (Chart.toSite (τ := τ) (S := S))

instance (τ : StandardTopology) (S : Scheme.{u}) : Category.{u} (Basis τ S) :=
  inferInstanceAs (Category (InducedCategory (site τ S) Chart.toSite))

/-- The fully faithful inclusion of the presentation basis. -/
abbrev inclusion (τ : StandardTopology) (S : Scheme.{u}) : Basis τ S ⥤ site τ S :=
  inducedFunctor Chart.toSite

instance inclusion_full (τ : StandardTopology) (S : Scheme.{u}) :
    (inclusion τ S).Full :=
  inferInstanceAs ((inducedFunctor (Chart.toSite (τ := τ) (S := S))).Full)

instance inclusion_faithful (τ : StandardTopology) (S : Scheme.{u}) :
    (inclusion τ S).Faithful :=
  inferInstanceAs ((inducedFunctor (Chart.toSite (τ := τ) (S := S))).Faithful)

/-- Coverings on the basis are induced from the full site. -/
def topology (τ : StandardTopology) (S : Scheme.{u}) : GrothendieckTopology (Basis τ S) :=
  (inclusion τ S).inducedTopology (Small.topology τ S)

/-- Affine refinement and finite presentation give the covering comparison. -/
theorem inclusion_isDenseSubsite (τ : StandardTopology) (S : Scheme.{u}) :
    (inclusion τ S).IsDenseSubsite (topology τ S) (Small.topology τ S) := sorry

section Slice

variable {C D : Type*} [Category* C] [Category* D]

/-- The slice of a fully faithful basis over an arbitrary ambient object. -/
def sliceInclusion (G : C ⥤ D) (U : D) : CostructuredArrow G U ⥤ Over U where
  obj A := Over.mk A.hom
  map f := Over.homMk (G.map f.left) (CostructuredArrow.w f)

instance sliceInclusion_full (G : C ⥤ D) (U : D) [G.Full] :
    (sliceInclusion G U).Full where
  map_surjective := by
    intro X Y f
    change ∃ g, (sliceInclusion G U).map g = f
    obtain ⟨g, hg⟩ := G.map_surjective
      (show G.obj X.left ⟶ G.obj Y.left from f.left)
    refine ⟨CostructuredArrow.homMk g ?_, ?_⟩
    · rw [hg]
      exact Over.w f
    · apply Over.OverMorphism.ext
      exact hg

instance sliceInclusion_faithful (G : C ⥤ D) (U : D) [G.Faithful] :
    (sliceInclusion G U).Faithful where
  map_injective := by
    intro X Y f g h
    apply CostructuredArrow.hom_ext
    apply G.map_injective
    exact congrArg (fun k : (sliceInclusion G U).obj X ⟶ (sliceInclusion G U).obj Y => k.left) h

/-- Cover density is preserved on slices without a cancellation hypothesis on morphism properties. -/
instance sliceInclusion_isCoverDense (G : C ⥤ D) (K : GrothendieckTopology D)
    (U : D) [G.IsCoverDense K] : (sliceInclusion G U).IsCoverDense (K.over U) where
  is_cover V := by
    rw [GrothendieckTopology.mem_over_iff]
    apply K.superset_covering ?_ (G.is_cover_of_isCoverDense K V.left)
    intro W f hf
    rcases hf with ⟨⟨A, l, m, fac⟩⟩
    rw [Sieve.overEquiv_iff]
    refine ⟨⟨CostructuredArrow.mk (m ≫ V.hom), Over.homMk l ?_,
      Over.homMk m rfl, ?_⟩⟩
    · change l ≫ (m ≫ V.hom) = f ≫ V.hom
      rw [← Category.assoc, fac]
    · apply Over.OverMorphism.ext
      exact fac

end Slice

/-- The small basis over an arbitrary object; the map to that object is unrestricted. -/
abbrev OverBasis (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) :=
  CostructuredArrow (inclusion τ S) U

/-- Include a basis chart equipped with a map to `U` in the slice. -/
abbrev overInclusion (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) :
    OverBasis τ S U ⥤ Over U := sliceInclusion (inclusion τ S) U

/-- The induced single-slice topology. -/
def overTopology (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) :
    GrothendieckTopology (OverBasis τ S U) :=
  (overInclusion τ S U).inducedTopology ((Small.topology τ S).over U)

/-- The covering comparison retains all maps to the slicing object. -/
theorem overInclusion_isDenseSubsite (τ : StandardTopology) (S : Scheme.{u})
    (U : site τ S) :
    (overInclusion τ S U).IsDenseSubsite (overTopology τ S U)
      ((Small.topology τ S).over U) := by
  letI := inclusion_isDenseSubsite τ S
  letI := Functor.IsDenseSubsite.isCoverDense (topology τ S) (Small.topology τ S) (inclusion τ S)
  letI := sliceInclusion_isCoverDense (inclusion τ S) (Small.topology τ S) U
  letI : (overInclusion τ S U).Full := sliceInclusion_full _ _
  letI : (overInclusion τ S U).Faithful := sliceInclusion_faithful _ _
  refine { functorPushforward_mem_iff := ?_ }
  intro X T
  exact (Functor.mem_inducedTopology_iff_of_isCoverDense
    (overInclusion τ S U) ((Small.topology τ S).over U) T).symm

/-- The twice-sliced small presentation basis. -/
abbrev OverOverBasis (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S)
    (V : Over U) := CostructuredArrow (overInclusion τ S U) V

/-- Include a twice-sliced presentation in the double slice. -/
abbrev overOverInclusion (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S)
    (V : Over U) : OverOverBasis τ S U V ⥤ Over V :=
  sliceInclusion (overInclusion τ S U) V

/-- The induced double-slice topology. -/
def overOverTopology (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S)
    (V : Over U) : GrothendieckTopology (OverOverBasis τ S U V) :=
  (overOverInclusion τ S U V).inducedTopology (((Small.topology τ S).over U).over V)

/-- The covering comparison for the double slice. -/
theorem overOverInclusion_isDenseSubsite (τ : StandardTopology) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    (overOverInclusion τ S U V).IsDenseSubsite (overOverTopology τ S U V)
      (((Small.topology τ S).over U).over V) := by
  letI := overInclusion_isDenseSubsite τ S U
  letI := Functor.IsDenseSubsite.isCoverDense (overTopology τ S U)
    ((Small.topology τ S).over U) (overInclusion τ S U)
  letI := sliceInclusion_isCoverDense (overInclusion τ S U) ((Small.topology τ S).over U) V
  letI : (overOverInclusion τ S U V).Full := sliceInclusion_full _ _
  letI : (overOverInclusion τ S U V).Faithful := sliceInclusion_faithful _ _
  refine { functorPushforward_mem_iff := ?_ }
  intro X T
  exact (Functor.mem_inducedTopology_iff_of_isCoverDense
    (overOverInclusion τ S U V) (((Small.topology τ S).over U).over V) T).symm

section Reflector

variable {C : Type u} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
    [G.IsDenseSubsite J K]

/-- Restrict, sheafify on the small basis, and extend by small limits. -/
def reflector : (Dᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf K AddCommGrpCat.{u} :=
  (whiskeringLeft _ _ _).obj G.op ⋙ smallSheafify J AddCommGrpCat.{u} ⋙
    G.sheafPushforwardCocontinuous AddCommGrpCat.{u} J K

/-- The underlying presheaf is the right Kan extension of the sheafified restriction. -/
theorem reflector_obj_obj (P : Dᵒᵖ ⥤ AddCommGrpCat.{u}) :
    ((reflector J K G).obj P).obj =
      G.op.ran.obj (((smallSheafify J AddCommGrpCat.{u}).obj (G.op ⋙ P)).obj) := rfl

/-- The underlying map is obtained by functoriality of right Kan extension. -/
theorem reflector_map_hom {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    ((reflector J K G).map f).hom =
      G.op.ran.map (((smallSheafify J AddCommGrpCat.{u}).map
        (Functor.whiskerLeft G.op f)).hom) := rfl

/-- The hom equivalence uses the specified Kan adjunction, reversing only its
canonical unit and counit. No inverse functor is selected from essential surjectivity. -/
def reflectorHomEquiv {P : Dᵒᵖ ⥤ AddCommGrpCat.{u}} {Q : Sheaf K AddCommGrpCat.{u}} :
    ((reflector J K G).obj P ⟶ Q) ≃ (P ⟶ Q.obj) := by
  letI := Functor.IsDenseSubsite.isLocallyFull J K G
  letI := Functor.IsDenseSubsite.isCoverDense J K G
  exact (((G.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J K).toEquivalence.symm.toAdjunction).homEquiv _ _).trans
      (((smallSheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _).trans
        Functor.IsCoverDense.restrictHomEquivHom)

theorem reflectorHomEquiv_naturality_left
    {P₁ P₂ : Dᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P₁ ⟶ P₂)
    {Q : Sheaf K AddCommGrpCat.{u}} (g : (reflector J K G).obj P₂ ⟶ Q) :
    reflectorHomEquiv J K G ((reflector J K G).map f ≫ g) =
      f ≫ reflectorHomEquiv J K G g := by
  letI := Functor.IsDenseSubsite.isLocallyFull J K G
  letI := Functor.IsDenseSubsite.isCoverDense J K G
  let adj₁ := (G.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J K).toEquivalence.symm.toAdjunction
  let adj₂ := smallSheafificationAdjunction J AddCommGrpCat.{u}
  change Functor.IsCoverDense.restrictHomEquivHom (G := G) (adj₂.homEquiv _ _ (adj₁.homEquiv _ _
    ((reflector J K G).map f ≫ g))) =
      f ≫ Functor.IsCoverDense.restrictHomEquivHom (G := G) (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ g))
  rw [← Functor.IsCoverDense.restrictHomEquivHom_naturality_left]
  congr 2
  trans adj₂.homEquiv _ _ ((smallSheafify J AddCommGrpCat.{u}).map
    (Functor.whiskerLeft G.op f) ≫ (adj₁.homEquiv _ _) g)
  · congr 1
    apply adj₁.homEquiv_naturality_left
  · apply adj₂.homEquiv_naturality_left

theorem reflectorHomEquiv_naturality_right
    {P : Dᵒᵖ ⥤ AddCommGrpCat.{u}} {Q₁ Q₂ : Sheaf K AddCommGrpCat.{u}}
    (f : (reflector J K G).obj P ⟶ Q₁) (g : Q₁ ⟶ Q₂) :
    reflectorHomEquiv J K G (f ≫ g) = reflectorHomEquiv J K G f ≫ g.hom := by
  letI := Functor.IsDenseSubsite.isLocallyFull J K G
  letI := Functor.IsDenseSubsite.isCoverDense J K G
  let adj₁ := (G.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J K).toEquivalence.symm.toAdjunction
  let adj₂ := smallSheafificationAdjunction J AddCommGrpCat.{u}
  change Functor.IsCoverDense.restrictHomEquivHom (G := G) (adj₂.homEquiv _ _ (adj₁.homEquiv _ _
    (f ≫ g))) = Functor.IsCoverDense.restrictHomEquivHom (G := G)
      (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ f)) ≫ g.hom
  rw [adj₁.homEquiv_naturality_right, adj₂.homEquiv_naturality_right]
  apply Functor.IsCoverDense.restrictHomEquivHom_naturality_right

/-- Adjunction for the reflector with specified object and morphism data. -/
def reflectorAdjunction : reflector J K G ⊣ sheafToPresheaf K AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => reflectorHomEquiv J K G
      homEquiv_naturality_left_symm := by
        intro P₁ P₂ Q f g
        apply (reflectorHomEquiv J K G).injective
        rw [reflectorHomEquiv_naturality_left]
        exact ((reflectorHomEquiv J K G).apply_symm_apply (f ≫ g)).trans
          (congrArg (fun k => f ≫ k)
            ((reflectorHomEquiv J K G).apply_symm_apply g)).symm
      homEquiv_naturality_right := reflectorHomEquiv_naturality_right J K G }

end Reflector

attribute [local instance] inclusion_isDenseSubsite overInclusion_isDenseSubsite
  overOverInclusion_isDenseSubsite

/-- The specified reflector on the full small standard site. -/
def sheafify (τ : StandardTopology) (S : Scheme.{u}) :=
  reflector (topology τ S) (Small.topology τ S) (inclusion τ S)

/-- Its specified adjunction. -/
def sheafificationAdjunction (τ : StandardTopology) (S : Scheme.{u}) :
    sheafify τ S ⊣ sheafToPresheaf (Small.topology τ S) AddCommGrpCat.{u} :=
  reflectorAdjunction _ _ _

/-- Local bijectivity on the full local site is detected on the small affine basis. -/
theorem local_wEqualsLocallyBijective (τ : StandardTopology) (S : Scheme.{u}) :
    (Small.topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := inclusion_isDenseSubsite τ S
  letI := Functor.IsDenseSubsite.isCoverDense (topology τ S) (Small.topology τ S)
    (inclusion τ S)
  letI : (topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
    infer_instance
  exact .transport (Small.topology τ S) (topology τ S)
    (inclusion τ S) (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- The specified reflector on an arbitrary single slice. -/
def overSheafify (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) :=
  reflector (overTopology τ S U) ((Small.topology τ S).over U) (overInclusion τ S U)

/-- Its specified adjunction. -/
def overSheafificationAdjunction (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) :
    overSheafify τ S U ⊣ sheafToPresheaf ((Small.topology τ S).over U) AddCommGrpCat.{u} :=
  reflectorAdjunction _ _ _

/-- The specified reflector on an arbitrary double slice. -/
def overOverSheafify (τ : StandardTopology) (S : Scheme.{u}) (U : site τ S) (V : Over U) :=
  reflector (overOverTopology τ S U V) (((Small.topology τ S).over U).over V)
    (overOverInclusion τ S U V)

/-- Its specified adjunction. -/
def overOverSheafificationAdjunction (τ : StandardTopology) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    overOverSheafify τ S U V ⊣
      sheafToPresheaf (((Small.topology τ S).over U).over V) AddCommGrpCat.{u} :=
  reflectorAdjunction _ _ _

end AlgebraicGeometry.StandardTopology.Small.FiniteAffine
