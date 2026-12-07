module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.Abelian
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Abelian sheafification on slices of the small étale site

The slice basis consists of actual arrows from the small atlas charts to the
specified étale object. Native small-site sheafification and dense-subsite
right Kan extension keep the original coefficient universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace CategoryTheory.SmallCoverDenseAdditive

open CategoryTheory.Limits

variable {C : Type u} [Category.{u} C] {D : Type*} [Category.{u} D]
    (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.Full] [G.Faithful] [G.IsCoverDense K]

local notation "J" => G.inducedTopology K

/-- Restriction and the actual right Kan extension give the comparison. -/
def comparison : Sheaf K AddCommGrpCat.{u} ≌ Sheaf J AddCommGrpCat.{u} :=
  (G.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J K).toEquivalence

/-- Restrict, apply the small-site plus construction, and right Kan extend. -/
def sheafify : (Dᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf K AddCommGrpCat.{u} :=
  (Functor.whiskeringLeft _ _ _).obj G.op ⋙ presheafToSheaf J AddCommGrpCat.{u} ⋙
    (comparison G K).inverse

/-- The Hom comparison uses the specified right Kan extension and dense gluing. -/
def homEquiv (P : Dᵒᵖ ⥤ AddCommGrpCat.{u}) (Q : Sheaf K AddCommGrpCat.{u}) :
    ((sheafify G K).obj P ⟶ Q) ≃ (P ⟶ Q.obj) :=
  (((comparison G K).symm.toAdjunction.homEquiv _ _).trans
    (((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _).trans
      (Functor.IsCoverDense.restrictHomEquivHom (G := G))))

theorem homEquiv_naturality_left
    {P₁ P₂ : Dᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P₁ ⟶ P₂)
    {Q : Sheaf K AddCommGrpCat.{u}} (g : (sheafify G K).obj P₂ ⟶ Q) :
    homEquiv G K P₁ Q ((sheafify G K).map f ≫ g) = f ≫ homEquiv G K P₂ Q g := by
  let comparisonAdj := (comparison G K).symm.toAdjunction
  let sheafificationAdj := sheafificationAdjunction J AddCommGrpCat.{u}
  change Functor.IsCoverDense.restrictHomEquivHom
      (sheafificationAdj.homEquiv _ _ (comparisonAdj.homEquiv _ _
        ((sheafify G K).map f ≫ g))) =
    f ≫ Functor.IsCoverDense.restrictHomEquivHom
      (sheafificationAdj.homEquiv _ _ (comparisonAdj.homEquiv _ _ g))
  rw [← Functor.IsCoverDense.restrictHomEquivHom_naturality_left]
  congr 2
  trans sheafificationAdj.homEquiv _ _
    ((presheafToSheaf J AddCommGrpCat.{u}).map (G.op.whiskerLeft f) ≫
      comparisonAdj.homEquiv _ _ g)
  · congr 1
    apply comparisonAdj.homEquiv_naturality_left
  · apply sheafificationAdj.homEquiv_naturality_left

/-- The actual original-universe sheafification adjunction. -/
def adjunction : sheafify G K ⊣ sheafToPresheaf K AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv G K
      homEquiv_naturality_left_symm := fun {P₁ P₂ Q} f g ↦
        (homEquiv G K P₁ Q).injective (by
          rw [homEquiv_naturality_left G K f]
          exact ((homEquiv G K P₁ Q).apply_symm_apply (f ≫ g)).trans
            (congrArg (fun result ↦ f ≫ result)
              ((homEquiv G K P₂ Q).apply_symm_apply g)).symm)
      homEquiv_naturality_right := by
        intro P Q₁ Q₂ f g
        let comparisonAdj := (comparison G K).symm.toAdjunction
        let sheafificationAdj := sheafificationAdjunction J AddCommGrpCat.{u}
        change Functor.IsCoverDense.restrictHomEquivHom
            (sheafificationAdj.homEquiv _ _ (comparisonAdj.homEquiv _ _ (f ≫ g))) =
          Functor.IsCoverDense.restrictHomEquivHom
            (sheafificationAdj.homEquiv _ _ (comparisonAdj.homEquiv _ _ f)) ≫ g.hom
        rw [comparisonAdj.homEquiv_naturality_right,
          sheafificationAdj.homEquiv_naturality_right]
        apply Functor.IsCoverDense.restrictHomEquivHom_naturality_right }

end CategoryTheory.SmallCoverDenseAdditive

/-- Small cover-dense charts give additive sheafification with an actual Ran inverse. -/
theorem CategoryTheory.additiveSheafification_of_small_coverDense
    {C : Type u} [Category.{u} C] {D : Type*} [Category.{u} D]
    (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.Full] [G.Faithful] [G.IsCoverDense K] :
    HasSheafify K AddCommGrpCat.{u} ∧ K.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let J := G.inducedTopology K
  letI : G.IsDenseSubsite J K := inferInstance
  constructor
  · letI : CategoryTheory.Limits.PreservesFiniteLimits
        (SmallCoverDenseAdditive.sheafify G K) := by
      unfold SmallCoverDenseAdditive.sheafify
      infer_instance
    exact HasSheafify.mk' K AddCommGrpCat.{u} (SmallCoverDenseAdditive.adjunction G K)
  · exact GrothendieckTopology.WEqualsLocallyBijective.transport K J G
      (Functor.IsDenseSubsite.coverPreserving J K G)

/-- Cover density passes to the actual category of arrows into a fixed object. -/
theorem CategoryTheory.Functor.IsCoverDense.toOver_slice
    {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (K : GrothendieckTopology D) [G.IsCoverDense K] (V : D) :
    (CostructuredArrow.toOver G V).IsCoverDense (K.over V) := by
  constructor
  intro T
  rw [GrothendieckTopology.mem_over_iff]
  apply K.superset_covering _ (G.is_cover_of_isCoverDense K T.left)
  rintro W f ⟨⟨i, a, b, hab⟩⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨⟨CostructuredArrow.mk (b ≫ T.hom),
    Over.homMk a (by change a ≫ (b ≫ T.hom) = f ≫ T.hom; rw [← Category.assoc, hab]),
    Over.homMk b,
    by ext; exact hab⟩⟩

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.SmallAtlas

/-- The arrows from the supplied small atlas charts cover the actual slice. -/
theorem over_coverDense {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : Over S) (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]
    (ha : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) a)
    (V : smallEtaleSite X) :
    (CostructuredArrow.toOver (inclusion U a) V).IsCoverDense
      ((smallEtaleTopology X).over V) :=
  by
    letI := inclusion_coverDense U a ha
    exact CategoryTheory.Functor.IsCoverDense.toOver_slice
      (inclusion U a) (smallEtaleTopology X) V

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.SmallAtlas

namespace AlgebraicGeometry.AlgebraicSpace

/-- Abelian sheafification on a slice uses the original small atlas arrows. -/
theorem smallEtaleOverAbelianSheafification {S : Scheme.{u}} (X : AlgebraicSpace S)
    (V : smallEtaleSite X) :
    HasWeakSheafify ((smallEtaleTopology X).over V) AddCommGrpCat.{u} := by
  let U := AtlasInput.scheme X
  let a := AtlasInput.map X
  letI : AlgebraicSpace.Etale a := AtlasInput.etale X
  let G := CostructuredArrow.toOver (PullbackFactory.SmallAtlas.inclusion U a) V
  let K := (smallEtaleTopology X).over V
  letI : G.IsCoverDense K :=
    PullbackFactory.SmallAtlas.over_coverDense U a (AtlasInput.locallySurjective X) V
  exact Functor.IsDenseSubsite.hasWeakSheafify_of_isEquivalence
    (G.inducedTopology K) K G AddCommGrpCat.{u}

end AlgebraicGeometry.AlgebraicSpace
