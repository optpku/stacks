module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData

/-!
# Descent data and coproducts of algebraic spaces

Taking coproducts identifies descent data for a small family with descent data for its
induced coproduct morphism. Restriction along the coproduct injections is the inverse.
-/

-- Public constructions retain their explicit bodies while their implementation facts stay private.
set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.DescentData

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

/-- Morphisms out of the explicit coproduct are determined on its summands. -/
private theorem coproduct_hom_ext {G : I → AlgebraicSpace S} {P : AlgebraicSpace S}
    {a b : coproduct G ⟶ P}
    (h : ∀ i, coproductι G i ≫ a = coproductι G i ≫ b) : a = b := by
  obtain ⟨q, _, hq⟩ := coproductSheaf_universal G P.functorOfPoints P.isSheaf
    (fun i ↦ coproductι G i ≫ a)
  exact (hq a (fun _ ↦ rfl)).trans (hq b (fun i ↦ (h i).symm)).symm

/-- The explicit inverse of the pullback-coproduct comparison preserves the second projection. -/
@[reassoc]
private theorem pullbackCoproductInv_snd {G : I → AlgebraicSpace S}
    {P Z : AlgebraicSpace S} (h : ∀ i, G i ⟶ P) (g : Z ⟶ P) :
    pullbackCoproductInv h g ≫
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (h i) g P.isSheaf P.representableDiagonal) =
      AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductDesc h) g P.isSheaf P.representableDiagonal := by
  have hp : pullbackCoproductHom h g ≫
      AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductDesc h) g P.isSheaf P.representableDiagonal =
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (h i) g P.isSheaf P.representableDiagonal) := by
    apply coproduct_hom_ext
    intro i
    rw [← Category.assoc, pullbackCoproductHom_ι, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd, coproductι_desc]
  rw [← hp, ← Category.assoc, pullbackCoproduct_inv_hom_id, Category.id_comp]

/-- The explicit inverse of the pullback-coproduct comparison preserves the first projection. -/
@[reassoc]
private theorem pullbackCoproductInv_fst {G : I → AlgebraicSpace S}
    {P Z : AlgebraicSpace S} (h : ∀ i, G i ⟶ P) (g : Z ⟶ P) :
    pullbackCoproductInv h g ≫
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (h i) g P.isSheaf P.representableDiagonal ≫
          coproductι G i) =
      AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductDesc h) g P.isSheaf P.representableDiagonal := by
  have hp : pullbackCoproductHom h g ≫
      AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductDesc h) g P.isSheaf P.representableDiagonal =
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (h i) g P.isSheaf P.representableDiagonal ≫
          coproductι G i) := by
    apply coproduct_hom_ext
    intro i
    rw [← Category.assoc, pullbackCoproductHom_ι, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst, coproductι_desc]
  rw [← hp, ← Category.assoc, pullbackCoproduct_inv_hom_id, Category.id_comp]

/-- The coproduct of a small family of algebraic spaces, regarded as a family indexed by
`PUnit`. -/
abbrev coproductFamily : PUnit.{v + 1} → AlgebraicSpace S :=
  fun _ ↦ coproduct Xᵢ

/-- The singleton family whose sole map is the coproduct of the original maps `f i`. -/
abbrev coproductArrow : ∀ p : PUnit.{v + 1}, coproductFamily Xᵢ p ⟶ X :=
  fun _ ↦ coproductDesc f

/-- Each coproduct inclusion triangles with `coproductArrow` to recover the original map. -/
theorem coproductInjection_fac (i : I) :
    coproductι Xᵢ i ≫ coproductArrow Xᵢ f PUnit.unit = f i ≫ 𝟙 X := by
  simpa only [coproductArrow, Category.comp_id] using coproductι_desc f i

/-- Restriction along all coproduct inclusions, from descent data for the coproduct morphism to
descent data for the original family. -/
noncomputable def restrictCoproduct :
    DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f) ⥤ DescentData Xᵢ f :=
  Pseudofunctor.DescentData.pullFunctor (overPseudofunctor S) (coproductInjection_fac Xᵢ f)

/-- The object over `coproduct Xᵢ` obtained by taking the coproduct of the component objects of a
descent datum. -/
noncomputable def assembledObject (D : DescentData Xᵢ f) : Over (coproduct Xᵢ) :=
  Over.mk (coproductDesc fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i)

/-- The coproduct of the underlying component maps of a morphism of descent data. -/
noncomputable def assembledMapLeft {D E : DescentData Xᵢ f} (ψ : D ⟶ E) :
    coproduct (fun i ↦ (D.obj i).left) ⟶ coproduct (fun i ↦ (E.obj i).left) :=
  coproductDesc fun i ↦ (ψ.hom i).left ≫ coproductι (fun j ↦ (E.obj j).left) i

/-- The componentwise coproduct map respects the structure maps of assembled objects. -/
private theorem assembledObjectMap_fac {D E : DescentData Xᵢ f} (ψ : D ⟶ E) :
    assembledMapLeft Xᵢ f ψ ≫ (assembledObject Xᵢ f E).hom =
      (assembledObject Xᵢ f D).hom := by
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ (coproductDesc _ ≫ coproductDesc _) =
    coproductι _ i ≫ coproductDesc _
  rw [← Category.assoc, coproductι_desc, Category.assoc, coproductι_desc,
    coproductι_desc, ← Category.assoc, Over.w]

/-- A componentwise morphism of descent data induces a morphism between their assembled objects
over `coproduct Xᵢ`. -/
noncomputable def assembledObjectMap {D E : DescentData Xᵢ f} (ψ : D ⟶ E) :
    assembledObject Xᵢ f D ⟶ assembledObject Xᵢ f E :=
  Over.homMk (assembledMapLeft Xᵢ f ψ) (assembledObjectMap_fac Xᵢ f ψ)

/-- The assembled object map induced by an identity morphism is the identity. -/
theorem assembledObjectMap_id (D : DescentData Xᵢ f) :
    assembledObjectMap Xᵢ f (𝟙 D) = 𝟙 (assembledObject Xᵢ f D) := by
  apply Over.OverMorphism.ext
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ coproductDesc _ = coproductι _ i ≫ 𝟙 _
  rw [coproductι_desc]
  change 𝟙 _ ≫ coproductι _ i = coproductι _ i ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Assembled object maps preserve composition. -/
theorem assembledObjectMap_comp {D E F : DescentData Xᵢ f} (ψ : D ⟶ E) (χ : E ⟶ F) :
    assembledObjectMap Xᵢ f (ψ ≫ χ) =
      assembledObjectMap Xᵢ f ψ ≫ assembledObjectMap Xᵢ f χ := by
  apply Over.OverMorphism.ext
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ coproductDesc _ =
    coproductι _ i ≫ (coproductDesc _ ≫ coproductDesc _)
  rw [coproductι_desc, ← Category.assoc, coproductι_desc, Category.assoc,
    coproductι_desc]
  rfl

/-- Structure-map triangle for a summand of an assembled object. -/
private theorem assembledι_fac (D : DescentData Xᵢ f) (i : I) :
    coproductι (fun j ↦ (D.obj j).left) i ≫ (assembledObject Xᵢ f D).hom =
      (D.obj i).hom ≫ coproductι Xᵢ i := by
  exact coproductι_desc _ i

/-- The first projection of the fibre product of `Vⱼ` with `Z` along `a`. -/
private noncomputable def summandPullbackFst (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a : Z ⟶ coproduct Xᵢ) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
      (D.obj j).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst ((D.obj j).hom ≫ coproductι Xᵢ j) a
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The second projection of the fibre product of `Vⱼ` with `Z` along `a`. -/
private noncomputable def summandPullbackSnd (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a : Z ⟶ coproduct Xᵢ) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶ Z :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd ((D.obj j).hom ≫ coproductι Xᵢ j) a
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The comparison of `W = Z ×_Y Vⱼ` with `Xₖ` along the map `W ⟶ Y` induced by `b`. -/
abbrev assembledHomLocalObj (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) : AlgebraicSpace S :=
  pullbackSummands (coproductι Xᵢ) (summandPullbackSnd Xᵢ f D a j ≫ b) k

/-- The map from a local overlap piece to `Xₖ`. -/
private noncomputable def assembledHomLocalToXₖ (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶ Xᵢ k :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductι Xᵢ k) (summandPullbackSnd Xᵢ f D a j ≫ b)
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The map from a local overlap piece to `W = Z ×_Y Vⱼ`. -/
noncomputable def assembledHomLocalToW (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶
      AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductι Xᵢ k) (summandPullbackSnd Xᵢ f D a j ≫ b)
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The map from a local overlap piece to `Xⱼ`. -/
private noncomputable def assembledHomLocalToXⱼ (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶ Xᵢ j :=
  assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackFst Xᵢ f D a j ≫ (D.obj j).hom

/-- The two maps from a local overlap piece to `X` agree. -/
private theorem assembledHomLocal_source_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    assembledHomLocalToXⱼ Xᵢ f D a b j k ≫ f j =
      assembledHomLocalToXₖ Xᵢ f D a b j k ≫ f k := by
  have hj := (AlgebraicGeometry.AlgebraicSpace.isPullback ((D.obj j).hom ≫ coproductι Xᵢ j) a).w
  have hk := (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductι Xᵢ k)
    (summandPullbackSnd Xᵢ f D a j ≫ b)).w
  calc
    assembledHomLocalToXⱼ Xᵢ f D a b j k ≫ f j =
        assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackFst Xᵢ f D a j ≫
          (D.obj j).hom ≫ coproductι Xᵢ j ≫ coproductDesc f := by
      rw [coproductι_desc]
      rfl
    _ = assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackSnd Xᵢ f D a j ≫
        a ≫ coproductDesc f := by
      have hh := congrArg
        (fun m ↦ assembledHomLocalToW Xᵢ f D a b j k ≫ m ≫ coproductDesc f) hj
      simp only [Category.assoc] at hh
      convert hh using 1 <;> rfl
    _ = assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackSnd Xᵢ f D a j ≫
        b ≫ coproductDesc f := by rw [ha, hb]
    _ = assembledHomLocalToXₖ Xᵢ f D a b j k ≫ f k := by
      have hh := (congrArg (fun m ↦ m ≫ coproductDesc f) hk).symm
      simp only [Category.assoc, coproductι_desc] at hh
      convert hh using 1 <;> rfl

/-- The cone identity lifting a local overlap piece into the slice pullback of `Vⱼ`. -/
private theorem assembledHomLocalSourceLift_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) :
    assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackFst Xᵢ f D a j ≫
        (D.obj j).hom =
      𝟙 (assembledHomLocalObj Xᵢ f D a b j k) ≫ assembledHomLocalToXⱼ Xᵢ f D a b j k := by
  simp only [assembledHomLocalToXⱼ, Category.id_comp]

/-- The lift of a local overlap piece into the slice pullback of `Vⱼ` along the map to `Xⱼ`. -/
private noncomputable def assembledHomLocalSourceLift (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶
      ((overPullback (assembledHomLocalToXⱼ Xᵢ f D a b j k)).obj (D.obj j)).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (D.obj j).hom (assembledHomLocalToXⱼ Xᵢ f D a b j k)
    (assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackFst Xᵢ f D a j)
    (𝟙 _)
    (assembledHomLocalSourceLift_fac Xᵢ f D a b j k)

/-- On a local overlap piece, apply the original pairwise descent comparison and project to
`Vₖ`. -/
private noncomputable def assembledHomLocal (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶ (D.obj k).left :=
  assembledHomLocalSourceLift Xᵢ f D a b j k ≫
    (D.hom (assembledHomLocalToXₖ Xᵢ f D a b j k ≫ f k)
        (assembledHomLocalToXⱼ Xᵢ f D a b j k)
        (assembledHomLocalToXₖ Xᵢ f D a b j k)
        (assembledHomLocal_source_fac Xᵢ f D q a b ha hb j k) rfl).left ≫
    overPullbackFst (assembledHomLocalToXₖ Xᵢ f D a b j k) (D.obj k)

/-- The local descent comparison has the required structure map to its target summand. -/
private theorem assembledHomLocal_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    assembledHomLocal Xᵢ f D q a b ha hb j k ≫ (D.obj k).hom =
      assembledHomLocalToXₖ Xᵢ f D a b j k := by
  simp only [assembledHomLocal, Category.assoc, overPullback_condition]
  erw [Over.w_assoc]
  have hs : assembledHomLocalSourceLift Xᵢ f D a b j k ≫
      overPullbackSnd (assembledHomLocalToXⱼ Xᵢ f D a b j k) (D.obj j) = 𝟙 _ :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  change (assembledHomLocalSourceLift Xᵢ f D a b j k ≫
    overPullbackSnd (assembledHomLocalToXⱼ Xᵢ f D a b j k) (D.obj j)) ≫
      assembledHomLocalToXₖ Xᵢ f D a b j k = _
  rw [hs, Category.id_comp]

/-- The coproduct of the inclusions is the identity on the coproduct. -/
private theorem coproductDesc_ι (G : I → AlgebraicSpace S) :
    coproductDesc (coproductι G) = 𝟙 (coproduct G) := by
  apply coproduct_hom_ext
  intro i
  simp only [coproductι_desc, Category.comp_id]

/-- The identity cone relating `snd ≫ b` to the coproduct of the inclusions. -/
private theorem assembledHomSummandIdPullback_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j : I) :
    (summandPullbackSnd Xᵢ f D a j ≫ b) ≫ coproductDesc (coproductι Xᵢ) =
      𝟙 _ ≫ (summandPullbackSnd Xᵢ f D a j ≫ b) := by
  rw [coproductDesc_ι, Category.comp_id, Category.id_comp]

/-- The identity-pullback of `W` along the map to the coproduct induced by `b`. -/
private noncomputable def assembledHomSummandIdPullback (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a b : Z ⟶ coproduct Xᵢ) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
      AlgebraicGeometry.AlgebraicSpace.pullbackOver (coproductDesc (coproductι Xᵢ)) (summandPullbackSnd Xᵢ f D a j ≫ b)
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (coproductDesc (coproductι Xᵢ)) (summandPullbackSnd Xᵢ f D a j ≫ b)
    (summandPullbackSnd Xᵢ f D a j ≫ b) (𝟙 _)
    (assembledHomSummandIdPullback_fac Xᵢ f D a b j)

/-- From a summand fibre product, the twisted map to the coproduct of the component spaces. -/
private noncomputable def assembledHomSummandToV (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
      (assembledObject Xᵢ f D).left :=
  assembledHomSummandIdPullback Xᵢ f D a b j ≫
    pullbackCoproductInv (coproductι Xᵢ) (summandPullbackSnd Xᵢ f D a j ≫ b) ≫
      coproductDesc fun k ↦
        assembledHomLocal Xᵢ f D q a b ha hb j k ≫
          coproductι (fun i ↦ (D.obj i).left) k

/-- The twisted map to the assembled object lies over `b`. -/
private theorem assembledHomSummand_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j : I) :
    assembledHomSummandToV Xᵢ f D q a b ha hb j ≫ (assembledObject Xᵢ f D).hom =
      summandPullbackSnd Xᵢ f D a j ≫ b := by
  have hp :
      coproductDesc (fun k ↦ assembledHomLocal Xᵢ f D q a b ha hb j k ≫
          coproductι (fun i ↦ (D.obj i).left) k) ≫ (assembledObject Xᵢ f D).hom =
        coproductDesc (fun k ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductι Xᵢ k)
          (summandPullbackSnd Xᵢ f D a j ≫ b)
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal) ≫
            (summandPullbackSnd Xᵢ f D a j ≫ b) := by
    apply coproduct_hom_ext
    intro k
    rw [← Category.assoc, coproductι_desc, ← Category.assoc, coproductι_desc,
      Category.assoc, assembledι_fac, ← Category.assoc, assembledHomLocal_fac]
    exact (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductι Xᵢ k)
      (summandPullbackSnd Xᵢ f D a j ≫ b)).w
  have hs : assembledHomSummandIdPullback Xᵢ f D a b j ≫
      AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductDesc (coproductι Xᵢ)) (summandPullbackSnd Xᵢ f D a j ≫ b)
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal = 𝟙 _ :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  simp only [assembledHomSummandToV, Category.assoc]
  rw [hp]
  erw [pullbackCoproductInv_snd_assoc, reassoc_of% hs]

/-- The comparison from a summand fibre product of the assembled source to the fibre product
along `b`. -/
private noncomputable def assembledHomSummand (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
      AlgebraicGeometry.AlgebraicSpace.pullbackOver (assembledObject Xᵢ f D).hom b
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (assembledObject Xᵢ f D).hom b
    (assembledHomSummandToV Xᵢ f D q a b ha hb j)
    (summandPullbackSnd Xᵢ f D a j)
    (assembledHomSummand_fac Xᵢ f D q a b ha hb j)

/-- The underlying assembled comparison morphism, obtained by transporting the original pairwise
comparisons along the pullback-coproduct identification. -/
noncomputable def assembledHomLeft (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    ((overPullback a).obj (assembledObject Xᵢ f D)).left ⟶
      ((overPullback b).obj (assembledObject Xᵢ f D)).left :=
  pullbackCoproductInv (fun j ↦ (D.obj j).hom ≫ coproductι Xᵢ j) a ≫
    coproductDesc (fun j ↦ assembledHomSummand Xᵢ f D q a b ha hb j)

/-- The assembled comparison morphism is a morphism over the common test algebraic space. -/
private theorem assembledHomLeft_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    assembledHomLeft Xᵢ f D q a b ha hb ≫ overPullbackSnd b (assembledObject Xᵢ f D) =
      overPullbackSnd a (assembledObject Xᵢ f D) := by
  have hp : coproductDesc (fun j ↦ assembledHomSummand Xᵢ f D q a b ha hb j) ≫
      overPullbackSnd b (assembledObject Xᵢ f D) =
        coproductDesc (fun j ↦ summandPullbackSnd Xᵢ f D a j) := by
    apply coproduct_hom_ext
    intro j
    rw [← Category.assoc, coproductι_desc, coproductι_desc]
    exact AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  dsimp only [assembledHomLeft]
  rw [Category.assoc, hp]
  exact pullbackCoproductInv_snd _ _

/-- The descent comparison between two pullbacks of an assembled object. -/
noncomputable def assembledHom (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.obj (assembledObject Xᵢ f D) ⟶
      ((overPseudofunctor S).map b.op.toLoc).toFunctor.obj (assembledObject Xᵢ f D) :=
  Over.homMk (assembledHomLeft Xᵢ f D q a b ha hb)
    (assembledHomLeft_fac Xᵢ f D q a b ha hb)

/-- The assembled comparison maps commute with further pullback. -/
private theorem assembledHom_pull_source_fac {Z' Z : AlgebraicSpace S}
    (g : Z' ⟶ Z) (q : Z ⟶ X) (q' : Z' ⟶ X) (hq : g ≫ q = q')
    (a : Z ⟶ coproduct Xᵢ) (ha : a ≫ coproductDesc f = q)
    (ga : Z' ⟶ coproduct Xᵢ) (hga : g ≫ a = ga) :
    ga ≫ coproductDesc f = q' := by
  rw [← hga, Category.assoc, ha, hq]

/-- The assembled comparison maps commute with further pullback. -/
private theorem assembledHom_pull (D : DescentData Xᵢ f) {Z' Z : AlgebraicSpace S}
    (g : Z' ⟶ Z) (q : Z ⟶ X) (q' : Z' ⟶ X) (hq : g ≫ q = q')
    (a b : Z ⟶ coproduct Xᵢ) (ha : a ≫ coproductDesc f = q)
    (hb : b ≫ coproductDesc f = q) (ga gb : Z' ⟶ coproduct Xᵢ)
    (hga : g ≫ a = ga) (hgb : g ≫ b = gb) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor S)
        (assembledHom Xᵢ f D q a b ha hb) g ga gb =
      assembledHom Xᵢ f D q' ga gb
        (assembledHom_pull_source_fac Xᵢ f g q q' hq a ha ga hga)
        (assembledHom_pull_source_fac Xᵢ f g q q' hq b hb gb hgb) := sorry

/-- The assembled comparison for two equal component maps is the identity. -/
private theorem assembledHom_self (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a : Z ⟶ coproduct Xᵢ) (ha : a ≫ coproductDesc f = q) :
    assembledHom Xᵢ f D q a a ha ha = 𝟙 _ := sorry

/-- The assembled comparison maps satisfy the cocycle law. -/
private theorem assembledHom_comp (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b c : Z ⟶ coproduct Xᵢ) (ha : a ≫ coproductDesc f = q)
    (hb : b ≫ coproductDesc f = q) (hc : c ≫ coproductDesc f = q) :
    assembledHom Xᵢ f D q a b ha hb ≫ assembledHom Xᵢ f D q b c hb hc =
      assembledHom Xᵢ f D q a c ha hc := sorry

/-- Assemble a family-indexed descent datum by taking the coproduct of its component objects and
the coproduct of the pairwise comparison morphisms. -/
noncomputable def assembleCoproductObj (D : DescentData Xᵢ f) :
    DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f) where
  obj _ := assembledObject Xᵢ f D
  hom _ q _ _ a b ha hb := assembledHom Xᵢ f D q a b ha hb
  pullHom_hom _ _ g q q' hq _ _ a b ha hb ga gb hga hgb :=
    assembledHom_pull Xᵢ f D g q q' hq a b ha hb ga gb hga hgb
  hom_self _ q _ a ha := assembledHom_self Xᵢ f D q a ha
  hom_comp _ q _ _ _ a b c ha hb hc := assembledHom_comp Xᵢ f D q a b c ha hb hc

/-- Componentwise coproduct maps commute with the assembled descent comparisons. -/
private theorem assembledHom_naturality {D E : DescentData Xᵢ f} (ψ : D ⟶ E)
    {Z : AlgebraicSpace S} (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.map (assembledObjectMap Xᵢ f ψ) ≫
        assembledHom Xᵢ f E q a b ha hb =
      assembledHom Xᵢ f D q a b ha hb ≫
        ((overPseudofunctor S).map b.op.toLoc).toFunctor.map (assembledObjectMap Xᵢ f ψ) :=
  sorry

/-- Assemble a morphism of family-indexed descent data componentwise on coproducts. -/
noncomputable def assembleCoproductMap {D E : DescentData Xᵢ f} (ψ : D ⟶ E) :
    assembleCoproductObj Xᵢ f D ⟶ assembleCoproductObj Xᵢ f E where
  hom _ := assembledObjectMap Xᵢ f ψ
  comm _ q _ _ a b ha hb := assembledHom_naturality Xᵢ f ψ q a b ha hb

/-- Assembly carries an identity morphism to an identity morphism. -/
private theorem assembleCoproductMap_id (D : DescentData Xᵢ f) :
    assembleCoproductMap Xᵢ f (𝟙 D) = 𝟙 (assembleCoproductObj Xᵢ f D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  exact assembledObjectMap_id Xᵢ f D

/-- Assembly carries composition to composition. -/
private theorem assembleCoproductMap_comp {D E F : DescentData Xᵢ f} (ψ : D ⟶ E) (χ : E ⟶ F) :
    assembleCoproductMap Xᵢ f (ψ ≫ χ) =
      assembleCoproductMap Xᵢ f ψ ≫ assembleCoproductMap Xᵢ f χ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  exact assembledObjectMap_comp Xᵢ f ψ χ

/-- Assemble family-indexed descent data into descent data for the coproduct morphism by taking
coproducts of component objects and morphisms and transporting the overlap comparisons. -/
noncomputable def assembleCoproduct :
    DescentData Xᵢ f ⥤ DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f) where
  obj D := assembleCoproductObj Xᵢ f D
  map ψ := assembleCoproductMap Xᵢ f ψ
  map_id D := assembleCoproductMap_id Xᵢ f D
  map_comp ψ χ := assembleCoproductMap_comp Xᵢ f ψ χ

/-- The sole component of an assembled descent datum is the coproduct of the original component
spaces, mapped to `coproduct Xᵢ` by the coproduct of their structure maps. -/
theorem assembleCoproduct_obj (D : DescentData Xᵢ f) (p : PUnit.{v + 1}) :
    ((assembleCoproduct Xᵢ f).obj D).obj p = assembledObject Xᵢ f D := by rfl

/-- On underlying algebraic spaces, assembly sends a morphism to the coproduct of its component
maps. -/
theorem assembleCoproduct_map_left {D E : DescentData Xᵢ f} (ψ : D ⟶ E)
    (p : PUnit.{v + 1}) :
    (((assembleCoproduct Xᵢ f).map ψ).hom p).left = assembledMapLeft Xᵢ f ψ := by rfl

/-- The canonical map from one component to the corresponding pullback of the assembled object. -/
private noncomputable def unitComponentLeft (D : DescentData Xᵢ f) (i : I) :
    (D.obj i).left ⟶
      ((overPullback (coproductι Xᵢ i)).obj (assembledObject Xᵢ f D)).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (assembledObject Xᵢ f D).hom (coproductι Xᵢ i)
    (coproductι (fun j ↦ (D.obj j).left) i) (D.obj i).hom
    (assembledι_fac Xᵢ f D i)

/-- The forward unit component recovers the inclusion after the first projection. -/
@[reassoc]
private theorem unitComponentLeft_fst (D : DescentData Xᵢ f) (i : I) :
    unitComponentLeft Xᵢ f D i ≫
        overPullbackFst (coproductι Xᵢ i) (assembledObject Xᵢ f D) =
      coproductι (fun j ↦ (D.obj j).left) i := by
  exact AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _

/-- The canonical component map to the restriction of the assembled object lies over `Xᵢ i`. -/
private theorem unitComponentLeft_fac (D : DescentData Xᵢ f) (i : I) :
    unitComponentLeft Xᵢ f D i ≫ overPullbackSnd (coproductι Xᵢ i) (assembledObject Xᵢ f D) =
      (D.obj i).hom := by
  exact AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _

/-- The canonical component map from a descent datum to the restriction of its assembly. -/
private noncomputable def unitComponentMap (D : DescentData Xᵢ f) (i : I) :
    D.obj i ⟶ ((restrictCoproduct Xᵢ f).obj ((assembleCoproduct Xᵢ f).obj D)).obj i :=
  Over.homMk (unitComponentLeft Xᵢ f D i) (unitComponentLeft_fac Xᵢ f D i)

/-- The canonical component maps commute with every pairwise descent comparison. -/
private theorem unitComponent_comm (D : DescentData Xᵢ f) {Z : AlgebraicSpace S} (q : Z ⟶ X)
    {i j : I} (a : Z ⟶ Xᵢ i) (b : Z ⟶ Xᵢ j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.map (unitComponentMap Xᵢ f D i) ≫
        (((restrictCoproduct Xᵢ f).obj ((assembleCoproduct Xᵢ f).obj D)).hom q a b ha hb) =
      D.hom q a b ha hb ≫
        ((overPseudofunctor S).map b.op.toLoc).toFunctor.map (unitComponentMap Xᵢ f D j) :=
  sorry

/-- The canonical morphism from a family descent datum to the restriction of its assembled
descent datum. -/
private noncomputable def unitComponent (D : DescentData Xᵢ f) :
    D ⟶ (assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f).obj D where
  hom i := unitComponentMap Xᵢ f D i
  comm _ q _ _ a b ha hb := unitComponent_comm Xᵢ f D q a b ha hb

/-- The fibre product of `Vⱼ` with `Xᵢ` over the coproduct. -/
private noncomputable def unitInverseSummandObj (D : DescentData Xᵢ f) (i j : I) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) (coproductι Xᵢ i)
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The first projection of `unitInverseSummandObj` to `Vⱼ`. -/
private noncomputable def unitInverseSummandFst (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandObj Xᵢ f D i j ⟶ (D.obj j).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst ((D.obj j).hom ≫ coproductι Xᵢ j) (coproductι Xᵢ i)
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The second projection of `unitInverseSummandObj` to `Xᵢ`. -/
private noncomputable def unitInverseSummandSnd (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandObj Xᵢ f D i j ⟶ Xᵢ i :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd ((D.obj j).hom ≫ coproductι Xᵢ j) (coproductι Xᵢ i)
    (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal

/-- The map from a unit-inverse summand to `Xⱼ`. -/
private noncomputable def unitInverseSummandToXⱼ (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandObj Xᵢ f D i j ⟶ Xᵢ j :=
  unitInverseSummandFst Xᵢ f D i j ≫ (D.obj j).hom

/-- The two maps from a unit-inverse summand to `X` agree. -/
private theorem unitInverseSummand_source_fac (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandToXⱼ Xᵢ f D i j ≫ f j =
      unitInverseSummandSnd Xᵢ f D i j ≫ f i := by
  have hh := congrArg (fun m ↦ m ≫ coproductDesc f)
    (AlgebraicGeometry.AlgebraicSpace.isPullback ((D.obj j).hom ≫ coproductι Xᵢ j) (coproductι Xᵢ i)).w
  simp only [Category.assoc, coproductι_desc] at hh
  convert hh using 1 <;> rfl

/-- The cone identity lifting a unit-inverse summand into the slice pullback of `Vⱼ`. -/
private theorem unitInverseSummandSourceLift_fac (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandFst Xᵢ f D i j ≫ (D.obj j).hom =
      𝟙 (unitInverseSummandObj Xᵢ f D i j) ≫ unitInverseSummandToXⱼ Xᵢ f D i j := by
  simp only [unitInverseSummandToXⱼ, Category.id_comp]

/-- The lift of a unit-inverse summand into the slice pullback of `Vⱼ`. -/
private noncomputable def unitInverseSummandSourceLift (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandObj Xᵢ f D i j ⟶
      ((overPullback (unitInverseSummandToXⱼ Xᵢ f D i j)).obj (D.obj j)).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (D.obj j).hom (unitInverseSummandToXⱼ Xᵢ f D i j)
    (unitInverseSummandFst Xᵢ f D i j) (𝟙 _)
    (unitInverseSummandSourceLift_fac Xᵢ f D i j)

/-- On a unit-inverse summand, apply the original pairwise descent comparison and project to
`Vᵢ`. -/
private noncomputable def unitInverseSummand (D : DescentData Xᵢ f) (i j : I) :
    unitInverseSummandObj Xᵢ f D i j ⟶ (D.obj i).left :=
  unitInverseSummandSourceLift Xᵢ f D i j ≫
    (D.hom (unitInverseSummandSnd Xᵢ f D i j ≫ f i)
        (unitInverseSummandToXⱼ Xᵢ f D i j)
        (unitInverseSummandSnd Xᵢ f D i j)
        (unitInverseSummand_source_fac Xᵢ f D i j) rfl).left ≫
    overPullbackFst (unitInverseSummandSnd Xᵢ f D i j) (D.obj i)

/-- The explicit inverse of a unit component, obtained by transporting along the
pullback-coproduct identification and applying the original pairwise comparisons. -/
private noncomputable def unitInverseLeft (D : DescentData Xᵢ f) (i : I) :
    ((overPullback (coproductι Xᵢ i)).obj (assembledObject Xᵢ f D)).left ⟶ (D.obj i).left :=
  pullbackCoproductInv (fun j ↦ (D.obj j).hom ≫ coproductι Xᵢ j) (coproductι Xᵢ i) ≫
    coproductDesc fun j ↦ unitInverseSummand Xᵢ f D i j

/-- The underlying inverse to a unit component lies over `Xᵢ i`. -/
private theorem unitInverseLeft_fac (D : DescentData Xᵢ f) (i : I) :
    unitInverseLeft Xᵢ f D i ≫ (D.obj i).hom =
      overPullbackSnd (coproductι Xᵢ i) (assembledObject Xᵢ f D) := by
  have hp : coproductDesc (fun j ↦ unitInverseSummand Xᵢ f D i j) ≫ (D.obj i).hom =
      coproductDesc (fun j ↦ unitInverseSummandSnd Xᵢ f D i j) := by
    apply coproduct_hom_ext
    intro j
    rw [← Category.assoc, coproductι_desc, coproductι_desc]
    simp only [unitInverseSummand, Category.assoc, overPullback_condition]
    erw [Over.w_assoc]
    have hs : unitInverseSummandSourceLift Xᵢ f D i j ≫
        overPullbackSnd (unitInverseSummandToXⱼ Xᵢ f D i j) (D.obj j) = 𝟙 _ :=
      AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
    change (unitInverseSummandSourceLift Xᵢ f D i j ≫
      overPullbackSnd (unitInverseSummandToXⱼ Xᵢ f D i j) (D.obj j)) ≫
        unitInverseSummandSnd Xᵢ f D i j = _
    rw [hs, Category.id_comp]
  dsimp only [unitInverseLeft]
  rw [Category.assoc, hp]
  exact pullbackCoproductInv_snd _ _

/-- The explicit inverse of the unit component over `Xᵢ i`. -/
private noncomputable def unitInverseMap (D : DescentData Xᵢ f) (i : I) :
    ((restrictCoproduct Xᵢ f).obj ((assembleCoproduct Xᵢ f).obj D)).obj i ⟶ D.obj i :=
  Over.homMk (unitInverseLeft Xᵢ f D i) (unitInverseLeft_fac Xᵢ f D i)

/-- The inverse unit component maps commute with every pairwise descent comparison. -/
private theorem unitInverse_comm (D : DescentData Xᵢ f) {Z : AlgebraicSpace S} (q : Z ⟶ X)
    {i j : I} (a : Z ⟶ Xᵢ i) (b : Z ⟶ Xᵢ j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.map (unitInverseMap Xᵢ f D i) ≫
        D.hom q a b ha hb =
      (((restrictCoproduct Xᵢ f).obj ((assembleCoproduct Xᵢ f).obj D)).hom q a b ha hb) ≫
        ((overPseudofunctor S).map b.op.toLoc).toFunctor.map (unitInverseMap Xᵢ f D j) :=
  sorry

/-- The explicit inverse of the unit component on family descent data. -/
private noncomputable def unitComponentInv (D : DescentData Xᵢ f) :
    (assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f).obj D ⟶ D where
  hom i := unitInverseMap Xᵢ f D i
  comm _ q _ _ a b ha hb := unitInverse_comm Xᵢ f D q a b ha hb

/-- The unit component followed by its explicit inverse is the identity. -/
private theorem unitComponent_hom_inv_id (D : DescentData Xᵢ f) :
    unitComponent Xᵢ f D ≫ unitComponentInv Xᵢ f D = 𝟙 D := sorry

/-- The explicit inverse followed by the unit component is the identity. -/
private theorem unitComponent_inv_hom_id (D : DescentData Xᵢ f) :
    unitComponentInv Xᵢ f D ≫ unitComponent Xᵢ f D =
      𝟙 ((assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f).obj D) := sorry

/-- The unit component as an isomorphism with an explicitly constructed inverse. -/
private noncomputable def unitComponentIso (D : DescentData Xᵢ f) :
    D ≅ (assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f).obj D where
  hom := unitComponent Xᵢ f D
  inv := unitComponentInv Xᵢ f D
  hom_inv_id := unitComponent_hom_inv_id Xᵢ f D
  inv_hom_id := unitComponent_inv_hom_id Xᵢ f D

/-- The unit components are natural in family-indexed descent data. -/
private theorem unitComponent_naturality {D E : DescentData Xᵢ f} (ψ : D ⟶ E) :
    ψ ≫ unitComponent Xᵢ f E =
      unitComponent Xᵢ f D ≫
        (assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f).map ψ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  apply Over.OverMorphism.ext
  change (ψ.hom i).left ≫ unitComponentLeft Xᵢ f E i =
    unitComponentLeft Xᵢ f D i ≫
      overPullbackMap (coproductι Xᵢ i) (assembledObjectMap Xᵢ f ψ)
  apply (AlgebraicGeometry.AlgebraicSpace.isPullback (assembledObject Xᵢ f E).hom (coproductι Xᵢ i)).hom_ext
  · erw [Category.assoc, Category.assoc, overPullbackMap_fst,
      unitComponentLeft_fst, ← Category.assoc, unitComponentLeft_fst]
    change (ψ.hom i).left ≫ coproductι (fun j ↦ (E.obj j).left) i =
      coproductι (fun j ↦ (D.obj j).left) i ≫
        coproductDesc (fun j ↦ (ψ.hom j).left ≫ coproductι (fun k ↦ (E.obj k).left) j)
    convert (coproductι_desc (G := fun j ↦ (D.obj j).left)
      (fun j ↦ (ψ.hom j).left ≫ coproductι (fun k ↦ (E.obj k).left) j) i).symm using 1 <;> rfl
  · change ((ψ.hom i).left ≫ unitComponentLeft Xᵢ f E i) ≫
        overPullbackSnd (coproductι Xᵢ i) (assembledObject Xᵢ f E) =
      (unitComponentLeft Xᵢ f D i ≫
        overPullbackMap (coproductι Xᵢ i) (assembledObjectMap Xᵢ f ψ)) ≫
          overPullbackSnd (coproductι Xᵢ i) (assembledObject Xᵢ f E)
    calc
      _ = (ψ.hom i).left ≫ (E.obj i).hom := by
        erw [Category.assoc, unitComponentLeft_fac Xᵢ f E i]
      _ = (D.obj i).hom := Over.w (ψ.hom i)
      _ = _ := by
        erw [Category.assoc, overPullbackMap_snd (coproductι Xᵢ i)
          (assembledObjectMap Xᵢ f ψ), unitComponentLeft_fac Xᵢ f D i]

/-- The canonical unit comparing a family descent datum with the restriction of its assembly. -/
noncomputable def coproductUnitIso :
    𝟭 (DescentData Xᵢ f) ≅ assembleCoproduct Xᵢ f ⋙ restrictCoproduct Xᵢ f :=
  NatIso.ofComponents (unitComponentIso Xᵢ f) (unitComponent_naturality Xᵢ f)

/-- The coproduct of the component pullback projections of a coproduct descent datum. -/
private noncomputable def counitComponentLeft
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).left ⟶ (E.obj PUnit.unit).left :=
  coproductDesc fun i ↦
    overPullbackFst (coproductι Xᵢ i) (E.obj PUnit.unit)

/-- The coproduct of the component pullback projections lies over `coproduct Xᵢ`. -/
private theorem counitComponentLeft_fac
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitComponentLeft Xᵢ f E ≫ (E.obj PUnit.unit).hom =
      (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).hom := by
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ (coproductDesc _ ≫ (E.obj PUnit.unit).hom) =
    coproductι _ i ≫ coproductDesc _
  rw [← Category.assoc, coproductι_desc, coproductι_desc]
  exact overPullback_condition _ _

/-- The counit component as a morphism of objects over `coproduct Xᵢ`. -/
private noncomputable def counitComponentMap
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E) ⟶ E.obj PUnit.unit :=
  Over.homMk (counitComponentLeft Xᵢ f E) (counitComponentLeft_fac Xᵢ f E)

/-- The counit component maps commute with the assembled descent comparisons. -/
private theorem counitComponent_comm
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f))
    {Z : AlgebraicSpace S} (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.map (counitComponentMap Xᵢ f E) ≫
        E.hom q a b ha hb =
      assembledHom Xᵢ f ((restrictCoproduct Xᵢ f).obj E) q a b ha hb ≫
        ((overPseudofunctor S).map b.op.toLoc).toFunctor.map (counitComponentMap Xᵢ f E) :=
  sorry

/-- The canonical morphism from the assembly of all restrictions to a descent datum for the
coproduct morphism. -/
private noncomputable def counitComponent
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f).obj E ⟶ E where
  hom _ := counitComponentMap Xᵢ f E
  comm _ q _ _ a b ha hb := counitComponent_comm Xᵢ f E q a b ha hb

/-- The mediating map from the unique component of a coproduct descent datum into the fibre
product along `coproductDesc (coproductι Xᵢ)`. -/
private theorem counitInverseIdPullback_fac
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (E.obj PUnit.unit).hom ≫ coproductDesc (coproductι Xᵢ) =
      𝟙 (E.obj PUnit.unit).left ≫ (E.obj PUnit.unit).hom := by
  rw [coproductDesc_ι, Category.comp_id, Category.id_comp]

/-- The mediating map from the unique component of a coproduct descent datum into the fibre
product along the coproduct of the inclusions. -/
private noncomputable def counitInverseIdPullback
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (E.obj PUnit.unit).left ⟶
      AlgebraicGeometry.AlgebraicSpace.pullbackOver (coproductDesc (coproductι Xᵢ)) (E.obj PUnit.unit).hom
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (coproductDesc (coproductι Xᵢ)) (E.obj PUnit.unit).hom
    (E.obj PUnit.unit).hom (𝟙 _)
    (counitInverseIdPullback_fac Xᵢ f E)

/-- The explicit inverse of the counit component on coproduct descent data. -/
private noncomputable def counitInverseLeft
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (E.obj PUnit.unit).left ⟶
      (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).left :=
  counitInverseIdPullback Xᵢ f E ≫
    pullbackCoproductInv (coproductι Xᵢ) (E.obj PUnit.unit).hom ≫
      coproductDesc fun i ↦
        (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
          (coproductι Xᵢ i : (Xᵢ i).functorOfPoints ⟶ (coproduct Xᵢ).functorOfPoints)
          ((E.obj PUnit.unit).hom : (E.obj PUnit.unit).left.functorOfPoints ⟶
            (coproduct Xᵢ).functorOfPoints)).hom ≫
          coproductι
            (fun j ↦ ((overPullback (coproductι Xᵢ j)).obj (E.obj PUnit.unit)).left) i

set_option maxHeartbeats 800000 in
/-- The explicit inverse of the counit component lies over `coproduct Xᵢ`. -/
private theorem counitInverseLeft_fac
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitInverseLeft Xᵢ f E ≫
        (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).hom =
      (E.obj PUnit.unit).hom := by
  let σ (i : I) :
      AlgebraicGeometry.AlgebraicSpace.pullbackOver (coproductι Xᵢ i) (E.obj PUnit.unit).hom
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
        ((overPullback (coproductι Xᵢ i)).obj (E.obj PUnit.unit)).left :=
    (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom).hom
  have hσ (i : I) : σ i ≫ overPullbackSnd (coproductι Xᵢ i) (E.obj PUnit.unit) =
      AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductι Xᵢ i) (E.obj PUnit.unit).hom
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal := by
    convert (pullbackSymmetry_hom_comp_snd (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom) using 1 <;> rfl
  have hp :
      (coproductDesc fun i ↦ σ i ≫ coproductι
        (fun j ↦ ((overPullback (coproductι Xᵢ j)).obj (E.obj PUnit.unit)).left) i) ≫
          (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).hom =
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductι Xᵢ i) (E.obj PUnit.unit).hom
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ≫ coproductι Xᵢ i) := by
    apply coproduct_hom_ext
    intro i
    rw [← Category.assoc, coproductι_desc, coproductι_desc, Category.assoc]
    erw [assembledι_fac Xᵢ f ((restrictCoproduct Xᵢ f).obj E) i]
    change σ i ≫ (overPullbackSnd (coproductι Xᵢ i) (E.obj PUnit.unit) ≫ coproductι Xᵢ i) = _
    rw [← Category.assoc, hσ]
  have hs : counitInverseIdPullback Xᵢ f E ≫
      AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductDesc (coproductι Xᵢ)) (E.obj PUnit.unit).hom
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal = (E.obj PUnit.unit).hom :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  change (counitInverseIdPullback Xᵢ f E ≫
    pullbackCoproductInv (coproductι Xᵢ) (E.obj PUnit.unit).hom ≫
      coproductDesc (fun i ↦ σ i ≫ coproductι
        (fun j ↦ ((overPullback (coproductι Xᵢ j)).obj (E.obj PUnit.unit)).left) i)) ≫
          (assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E)).hom = _
  rw [Category.assoc, Category.assoc, hp, pullbackCoproductInv_fst, hs]

/-- The explicit inverse of the counit component as a morphism over `coproduct Xᵢ`. -/
private noncomputable def counitInverseMap
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    E.obj PUnit.unit ⟶ assembledObject Xᵢ f ((restrictCoproduct Xᵢ f).obj E) :=
  Over.homMk (counitInverseLeft Xᵢ f E) (counitInverseLeft_fac Xᵢ f E)

set_option maxHeartbeats 800000 in
/-- The explicit counit maps are inverse already in the slice category. -/
private theorem counitComponentMap_hom_inv_id
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitComponentMap Xᵢ f E ≫ counitInverseMap Xᵢ f E = 𝟙 _ := by
  let σ (i : I) :
      AlgebraicGeometry.AlgebraicSpace.pullbackOver (coproductι Xᵢ i) (E.obj PUnit.unit).hom
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
        ((overPullback (coproductι Xᵢ i)).obj (E.obj PUnit.unit)).left :=
    (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom).hom
  let τ (i : I) :
      ((overPullback (coproductι Xᵢ i)).obj (E.obj PUnit.unit)).left ⟶
        AlgebraicGeometry.AlgebraicSpace.pullbackOver (coproductι Xᵢ i) (E.obj PUnit.unit).hom
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal :=
    (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom).inv
  have hτfst (i : I) : τ i ≫ AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (coproductι Xᵢ i) (E.obj PUnit.unit).hom
      (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal =
        overPullbackSnd (coproductι Xᵢ i) (E.obj PUnit.unit) := by
    convert (pullbackSymmetry_inv_comp_fst (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom) using 1 <;> rfl
  have hτsnd (i : I) : τ i ≫ AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductι Xᵢ i) (E.obj PUnit.unit).hom
      (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal =
        overPullbackFst (coproductι Xᵢ i) (E.obj PUnit.unit) := by
    convert (pullbackSymmetry_inv_comp_snd (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom) using 1 <;> rfl
  have hτσ (i : I) : τ i ≫ σ i = 𝟙 _ := by
    convert (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom).inv_hom_id using 1 <;> rfl
  have hi (i : I) : overPullbackFst (coproductι Xᵢ i) (E.obj PUnit.unit) ≫
      counitInverseIdPullback Xᵢ f E =
        τ i ≫ (coproductι (pullbackSummands (coproductι Xᵢ) (E.obj PUnit.unit).hom) i ≫
          pullbackCoproductHom (coproductι Xᵢ) (E.obj PUnit.unit).hom) := by
    rw [pullbackCoproductHom_ι]
    apply (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductDesc (coproductι Xᵢ))
      (E.obj PUnit.unit).hom).hom_ext
    · dsimp only [counitInverseIdPullback]
      simp only [Category.assoc]
      rw [AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst, ← Category.assoc, hτfst]
      exact overPullback_condition _ _
    · dsimp only [counitInverseIdPullback]
      simp only [Category.assoc]
      rw [AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd, Category.comp_id, hτsnd]
  apply Over.OverMorphism.ext
  apply coproduct_hom_ext
  intro i
  change coproductι (fun j ↦ ((overPullback (coproductι Xᵢ j)).obj (E.obj PUnit.unit)).left) i ≫
    (coproductDesc (fun j ↦ overPullbackFst (coproductι Xᵢ j) (E.obj PUnit.unit)) ≫
      (counitInverseIdPullback Xᵢ f E ≫
        pullbackCoproductInv (coproductι Xᵢ) (E.obj PUnit.unit).hom ≫
          coproductDesc (fun j ↦ σ j ≫ coproductι
            (fun k ↦ ((overPullback (coproductι Xᵢ k)).obj (E.obj PUnit.unit)).left) j))) =
              coproductι (fun k ↦ ((overPullback (coproductι Xᵢ k)).obj
                (E.obj PUnit.unit)).left) i ≫ 𝟙 _
  rw [← Category.assoc, coproductι_desc, Category.comp_id]
  rw [← Category.assoc (overPullbackFst (coproductι Xᵢ i) (E.obj PUnit.unit))
    (counitInverseIdPullback Xᵢ f E), hi]
  simp only [Category.assoc]
  rw [reassoc_of% (pullbackCoproduct_hom_inv_id (coproductι Xᵢ) (E.obj PUnit.unit).hom),
    coproductι_desc, ← Category.assoc, hτσ]
  all_goals
    convert (Category.id_comp (coproductι
      (fun k ↦ ((overPullback (coproductι Xᵢ k)).obj (E.obj PUnit.unit)).left) i)) using 1 <;> rfl

/-- The other inverse identity in the slice category. -/
private theorem counitComponentMap_inv_hom_id
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitInverseMap Xᵢ f E ≫ counitComponentMap Xᵢ f E = 𝟙 _ := by
  apply Over.OverMorphism.ext
  have hp :
      (coproductDesc fun i ↦
        (pullbackSymmetry (C := (Over S)ᵒᵖ ⥤ Type u)
          (coproductι Xᵢ i) (E.obj PUnit.unit).hom).hom ≫
            coproductι (fun j ↦ ((overPullback (coproductι Xᵢ j)).obj
              (E.obj PUnit.unit)).left) i) ≫ counitComponentLeft Xᵢ f E =
        coproductDesc (fun i ↦ AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (coproductι Xᵢ i) (E.obj PUnit.unit).hom
          (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal) := by
    apply coproduct_hom_ext
    intro i
    change coproductι _ i ≫ (coproductDesc _ ≫ coproductDesc _) =
      coproductι _ i ≫ coproductDesc _
    rw [← Category.assoc, coproductι_desc, Category.assoc, coproductι_desc, coproductι_desc]
    convert (pullbackSymmetry_hom_comp_fst (C := (Over S)ᵒᵖ ⥤ Type u)
      (coproductι Xᵢ i) (E.obj PUnit.unit).hom) using 1 <;> rfl
  change counitInverseLeft Xᵢ f E ≫ counitComponentLeft Xᵢ f E = 𝟙 _
  simp only [counitInverseLeft, Category.assoc]
  rw [hp]
  erw [pullbackCoproductInv_snd]
  exact AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _

/-- The inverse counit component maps commute with every pairwise descent comparison. -/
private theorem counitInverse_comm
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f))
    {Z : AlgebraicSpace S} (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) :
    ((overPseudofunctor S).map a.op.toLoc).toFunctor.map (counitInverseMap Xᵢ f E) ≫
        assembledHom Xᵢ f ((restrictCoproduct Xᵢ f).obj E) q a b ha hb =
      E.hom q a b ha hb ≫
        ((overPseudofunctor S).map b.op.toLoc).toFunctor.map (counitInverseMap Xᵢ f E) := by
  let A := ((overPseudofunctor S).map a.op.toLoc).toFunctor
  let B := ((overPseudofunctor S).map b.op.toLoc).toFunctor
  have h := counitComponent_comm Xᵢ f E q a b ha hb
  have hA : A.map (counitInverseMap Xᵢ f E) ≫
      A.map (counitComponentMap Xᵢ f E) = 𝟙 _ := by
    rw [← A.map_comp, counitComponentMap_inv_hom_id, A.map_id]
  have hB : B.map (counitComponentMap Xᵢ f E) ≫
      B.map (counitInverseMap Xᵢ f E) = 𝟙 _ := by
    rw [← B.map_comp, counitComponentMap_hom_inv_id, B.map_id]
  have hh := congrArg (fun k ↦ A.map (counitInverseMap Xᵢ f E) ≫ k ≫
    B.map (counitInverseMap Xᵢ f E)) h
  dsimp only [A, B] at hA hB
  simp only [← Category.assoc] at hh
  rw [hA, Category.id_comp] at hh
  rw [Category.assoc _ (B.map (counitComponentMap Xᵢ f E))
    (B.map (counitInverseMap Xᵢ f E)), hB, Category.comp_id] at hh
  exact hh.symm

/-- The explicit inverse of the counit component on coproduct descent data. -/
private noncomputable def counitComponentInv
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    E ⟶ (restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f).obj E where
  hom _ := counitInverseMap Xᵢ f E
  comm _ q _ _ a b ha hb := counitInverse_comm Xᵢ f E q a b ha hb

/-- The counit component followed by its explicit inverse is the identity. -/
private theorem counitComponent_hom_inv_id
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitComponent Xᵢ f E ≫ counitComponentInv Xᵢ f E =
      𝟙 ((restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f).obj E) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  exact counitComponentMap_hom_inv_id Xᵢ f E

/-- The explicit inverse followed by the counit component is the identity. -/
private theorem counitComponent_inv_hom_id
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    counitComponentInv Xᵢ f E ≫ counitComponent Xᵢ f E = 𝟙 E := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  exact counitComponentMap_inv_hom_id Xᵢ f E

/-- The counit component as an isomorphism with an explicitly constructed inverse. -/
private noncomputable def counitComponentIso
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :
    (restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f).obj E ≅ E where
  hom := counitComponent Xᵢ f E
  inv := counitComponentInv Xᵢ f E
  hom_inv_id := counitComponent_hom_inv_id Xᵢ f E
  inv_hom_id := counitComponent_inv_hom_id Xᵢ f E

/-- The counit components are natural in descent data for the coproduct morphism. -/
private theorem counitComponent_naturality
    {D E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)} (ψ : D ⟶ E) :
    (restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f).map ψ ≫ counitComponent Xᵢ f E =
      counitComponent Xᵢ f D ≫ ψ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  apply Over.OverMorphism.ext
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ (coproductDesc _ ≫ coproductDesc _) =
    coproductι _ i ≫ (coproductDesc _ ≫ (ψ.hom PUnit.unit).left)
  rw [← Category.assoc, coproductι_desc, Category.assoc, coproductι_desc,
    ← Category.assoc, coproductι_desc]
  exact overPullbackMap_fst _ _

/-- The canonical counit comparing the assembly of all restrictions with a descent datum for the
coproduct morphism. -/
private noncomputable def coproductCounitIso :
    restrictCoproduct Xᵢ f ⋙ assembleCoproduct Xᵢ f ≅
      𝟭 (DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) :=
  NatIso.ofComponents (counitComponentIso Xᵢ f) (counitComponent_naturality Xᵢ f)

/-- The unit and counit satisfy the triangle identity on assembled descent data. -/
private theorem coproductTriangle (D : DescentData Xᵢ f) :
    (assembleCoproduct Xᵢ f).map ((coproductUnitIso Xᵢ f).hom.app D) ≫
        (coproductCounitIso Xᵢ f).hom.app ((assembleCoproduct Xᵢ f).obj D) =
      𝟙 ((assembleCoproduct Xᵢ f).obj D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  apply Over.OverMorphism.ext
  apply coproduct_hom_ext
  intro i
  change coproductι _ i ≫ (coproductDesc _ ≫ coproductDesc _) = coproductι _ i ≫ 𝟙 _
  rw [← Category.assoc, coproductι_desc, Category.assoc, coproductι_desc,
    Category.comp_id]
  change unitComponentLeft Xᵢ f D i ≫
    overPullbackFst (coproductι Xᵢ i) (assembledObject Xᵢ f D) = coproductι (fun j ↦ (D.obj j).left) i
  exact unitComponentLeft_fst Xᵢ f D i

/-- The canonical equivalence between descent data for a family of morphisms of algebraic spaces
and descent data for the induced coproduct morphism. -/
noncomputable def coproductEquivalence :
    DescentData Xᵢ f ≌ DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f) where
  functor := assembleCoproduct Xᵢ f
  inverse := restrictCoproduct Xᵢ f
  unitIso := coproductUnitIso Xᵢ f
  counitIso := coproductCounitIso Xᵢ f
  functor_unitIso_comp D := coproductTriangle Xᵢ f D

/-- Restriction along the coproduct injections is an equivalence of categories. -/
instance instIsEquivalenceRestrictCoproduct : (restrictCoproduct Xᵢ f).IsEquivalence :=
  (coproductEquivalence Xᵢ f).isEquivalence_inverse

/-- Restriction of a coproduct descent datum at `i` is pullback along `coproductι Xᵢ i`. -/
theorem restrictCoproduct_obj
    (E : DescentData (coproductFamily Xᵢ) (coproductArrow Xᵢ f)) (i : I) :
    ((restrictCoproduct Xᵢ f).obj E).obj i =
      (overPullback (coproductι Xᵢ i)).obj (E.obj PUnit.unit) := by rfl

/-- Under `coproductEquivalence`, the sole component object is the coproduct of the component
spaces, with its induced map to `coproduct Xᵢ`. -/
theorem coproductEquivalence_obj (D : DescentData Xᵢ f) (p : PUnit.{v + 1}) :
    ((coproductEquivalence Xᵢ f).functor.obj D).obj p =
      Over.mk (coproductDesc fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) := by rfl

/-- The map assembled by `coproductEquivalence` is characterized on every coproduct injection by
the corresponding component map. -/
theorem coproductEquivalence_map_ι {D E : DescentData Xᵢ f} (ψ : D ⟶ E) (i : I) :
    coproductι (fun j ↦ (D.obj j).left) i ≫
        ((((coproductEquivalence Xᵢ f).functor.map ψ).hom PUnit.unit).left) =
      (ψ.hom i).left ≫ coproductι (fun j ↦ (E.obj j).left) i := by
  exact coproductι_desc _ i

/-- The `j`-th pullback-coproduct inclusion into the fibre product of an assembled object
along a map `a` to `coproduct Xᵢ`. -/
noncomputable def assembledHomSourceι (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (a : Z ⟶ coproduct Xᵢ) (j : I) :
    AlgebraicGeometry.AlgebraicSpace.pullbackOver ((D.obj j).hom ≫ coproductι Xᵢ j) a
        (coproduct Xᵢ).isSheaf (coproduct Xᵢ).representableDiagonal ⟶
      ((overPullback a).obj (assembledObject Xᵢ f D)).left :=
  coproductι (pullbackSummands (fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) a) j ≫
    pullbackCoproductHom (fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) a

/-- The local overlap comparison into the assembled object lies over `b`. -/
private theorem assembledHomLocalLift_fac (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    (assembledHomLocal Xᵢ f D q a b ha hb j k ≫
        coproductι (fun i ↦ (D.obj i).left) k) ≫ (assembledObject Xᵢ f D).hom =
      (assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackSnd Xᵢ f D a j) ≫ b := by
  rw [Category.assoc, assembledι_fac, ← Category.assoc, assembledHomLocal_fac]
  exact (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductι Xᵢ k)
    (summandPullbackSnd Xᵢ f D a j ≫ b)).w

/-- The original pairwise descent comparison `D.hom`, transported through the canonical overlap
pullbacks and included into the fibre product of the assembled object along `b`. -/
noncomputable def assembledHomLocalLift (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    assembledHomLocalObj Xᵢ f D a b j k ⟶
      ((overPullback b).obj (assembledObject Xᵢ f D)).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (assembledObject Xᵢ f D).hom b
    (assembledHomLocal Xᵢ f D q a b ha hb j k ≫
      coproductι (fun i ↦ (D.obj i).left) k)
    (assembledHomLocalToW Xᵢ f D a b j k ≫ summandPullbackSnd Xᵢ f D a j)
    (assembledHomLocalLift_fac Xᵢ f D q a b ha hb j k)

/-- Restricting the assembled comparison along the `j`-th then `k`-th pullback-coproduct
inclusions recovers the original pairwise descent comparison `D.hom`, transported through
the canonical overlap pullbacks. -/
theorem coproductEquivalence_hom_ι (D : DescentData Xᵢ f) {Z : AlgebraicSpace S}
    (q : Z ⟶ X) (a b : Z ⟶ coproduct Xᵢ)
    (ha : a ≫ coproductDesc f = q) (hb : b ≫ coproductDesc f = q) (j k : I) :
    assembledHomLocalToW Xᵢ f D a b j k ≫
        assembledHomSourceι Xᵢ f D a j ≫
          ((((coproductEquivalence Xᵢ f).functor.obj D).hom
            (i₁ := PUnit.unit) (i₂ := PUnit.unit) q a b ha hb).left) =
      assembledHomLocalLift Xᵢ f D q a b ha hb j k := by
  have hi : assembledHomLocalToW Xᵢ f D a b j k ≫
      assembledHomSummandIdPullback Xᵢ f D a b j =
        coproductι (pullbackSummands (coproductι Xᵢ) (summandPullbackSnd Xᵢ f D a j ≫ b)) k ≫
          pullbackCoproductHom (coproductι Xᵢ) (summandPullbackSnd Xᵢ f D a j ≫ b) := by
    apply (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductDesc (coproductι Xᵢ))
      (summandPullbackSnd Xᵢ f D a j ≫ b)).hom_ext
    · dsimp only [assembledHomSummandIdPullback]
      rw [Category.assoc, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst, pullbackCoproductHom_ι, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst]
      exact (AlgebraicGeometry.AlgebraicSpace.isPullback (coproductι Xᵢ k)
        (summandPullbackSnd Xᵢ f D a j ≫ b)).w.symm
    · dsimp only [assembledHomSummandIdPullback]
      rw [Category.assoc, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd, Category.comp_id,
        pullbackCoproductHom_ι, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd]
      rfl
  change (assembledHomLocalToW Xᵢ f D a b j k ≫
    (coproductι (pullbackSummands (fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) a) j ≫
      pullbackCoproductHom (fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) a)) ≫
        (pullbackCoproductInv (fun i ↦ (D.obj i).hom ≫ coproductι Xᵢ i) a ≫
          coproductDesc (fun i ↦ assembledHomSummand Xᵢ f D q a b ha hb i)) =
            assembledHomLocalLift Xᵢ f D q a b ha hb j k
  simp only [Category.assoc]
  rw [reassoc_of% (pullbackCoproduct_hom_inv_id
    (fun j ↦ (D.obj j).hom ≫ coproductι Xᵢ j) a), coproductι_desc]
  apply (AlgebraicGeometry.AlgebraicSpace.isPullback (assembledObject Xᵢ f D).hom b).hom_ext
  · dsimp only [assembledHomSummand, assembledHomLocalLift]
    rw [Category.assoc, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst, AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst]
    change assembledHomLocalToW Xᵢ f D a b j k ≫
      (assembledHomSummandIdPullback Xᵢ f D a b j ≫
        pullbackCoproductInv (coproductι Xᵢ) (summandPullbackSnd Xᵢ f D a j ≫ b) ≫
          coproductDesc (fun k ↦ assembledHomLocal Xᵢ f D q a b ha hb j k ≫
            coproductι (fun i ↦ (D.obj i).left) k)) =
              assembledHomLocal Xᵢ f D q a b ha hb j k ≫ coproductι (fun i ↦ (D.obj i).left) k
    rw [← Category.assoc (assembledHomLocalToW Xᵢ f D a b j k)
      (assembledHomSummandIdPullback Xᵢ f D a b j), hi]
    simp only [Category.assoc]
    rw [reassoc_of% (pullbackCoproduct_hom_inv_id (coproductι Xᵢ)
      (summandPullbackSnd Xᵢ f D a j ≫ b)), coproductι_desc]
  · dsimp only [assembledHomSummand, assembledHomLocalLift]
    rw [Category.assoc, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd, AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd]

end AlgebraicGeometry.AlgebraicSpace.DescentData
