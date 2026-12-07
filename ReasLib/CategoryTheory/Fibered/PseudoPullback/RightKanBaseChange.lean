module
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.CostructuredArrow
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Construction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite
open scoped BasedFunctor
noncomputable section
universe u v uX vX uY vY uS vS uA vA
namespace CategoryTheory.BasedCategory.PseudoPullback.RightKanBaseChange
variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)
variable [Functor.IsFibered.InGroupoids X.p] [Functor.IsFibered.InGroupoids S.p]
open BasedCategory.PseudoPullback

/-- Reverse indices retain the original second object and use the actual first-side Cartesian lift. -/
def reverseIndex (x : X.obj) (a : StructuredArrow (op (F.obj x)) G.toFunctor.op) :
    StructuredArrow (op x) (fst F G).toFunctor.op :=
  StructuredArrow.mk (Y := op ((swap G F).obj
      (CostructuredArrow.reversePair G F x
        (CategoryTheory.CostructuredArrow.mk a.hom.unop))))
    (CostructuredArrow.reverseArrow G F x
      (CategoryTheory.CostructuredArrow.mk a.hom.unop)).op

/-- Reverse indices carry a comma morphism by the specified Cartesian factor maps. -/
def reverseIndexMap (x : X.obj)
    {a b : StructuredArrow (op (F.obj x)) G.toFunctor.op} (k : a ⟶ b) :
    reverseIndex F G x a ⟶ reverseIndex F G x b := by
  let k' := (StructuredArrow.toCostructuredArrow' G.toFunctor (F.obj x)).map k.op
  refine StructuredArrow.homMk
    ((swap G F).map (CostructuredArrow.reversePairMap G F x k')).op ?_
  apply Quiver.Hom.unop_inj
  exact CostructuredArrow.reversePointMap_fac G F x k'

variable {A : Type uA} [Category.{vA} A]
variable (P : Y.objᵒᵖ ⥤ A)
abbrev originalDiagram (x : X.obj) :=
  StructuredArrow.proj (op (F.obj x)) G.toFunctor.op ⋙ P
abbrev changedDiagram (x : X.obj) :=
  StructuredArrow.proj (op x) (fst F G).toFunctor.op ⋙ (snd F G).toFunctor.op ⋙ P

/-- Compatible section families descend along the displayed reverse indices. -/
def reverseLimit (x : X.obj) [HasLimit (originalDiagram F G P x)]
    [HasLimit (changedDiagram F G P x)] :
    limit (changedDiagram F G P x) ⟶ limit (originalDiagram F G P x) :=
  limit.lift (originalDiagram F G P x)
    { pt := limit (changedDiagram F G P x)
      π := { app a := limit.π (changedDiagram F G P x) (reverseIndex F G x a)
             naturality := by
               intro a b k
               have h := limit.w (changedDiagram F G P x) (reverseIndexMap F G x k)
               change limit.π (changedDiagram F G P x) (reverseIndex F G x a) ≫
                   P.map k.right = _ at h
               change (𝟙 _) ≫ _ = _
               rw [Category.id_comp]
               exact h.symm } }

variable [∀ P : Y.objᵒᵖ ⥤ A, G.toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ Q : (BasedCategory.PseudoPullback F G).objᵒᵖ ⥤ A,
  (fst F G).toFunctor.op.HasPointwiseRightKanExtension Q]

/-- Native pointwise Kan comparisons and the actual reverse family map give the reverse component. -/
def reverseComponent (x : X.obj) :
    ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).obj (op x) ⟶
      (G.toFunctor.op.ran.obj P).obj (op (F.obj x)) :=
  ((fst F G).toFunctor.op.ranObjObjIsoLimit ((snd F G).toFunctor.op ⋙ P) (op x)).hom ≫
    reverseLimit F G P x ≫
    (G.toFunctor.op.ranObjObjIsoLimit P (op (F.obj x))).inv

/-- Forward indices use the supplied comparison isomorphism and given first-projection arrow. -/
def forwardIndex (x : X.obj) (a : StructuredArrow (op x) (fst F G).toFunctor.op) :
    StructuredArrow (op (F.obj x)) G.toFunctor.op :=
  StructuredArrow.mk (Y := op (sndObj a.right.unop))
    ((comparisonIsoApp a.right.unop).inv ≫ F.map a.hom.unop).op

/-- Forward indices transport a comma morphism by its actual second projection. -/
def forwardIndexMap (x : X.obj)
    {a b : StructuredArrow (op x) (fst F G).toFunctor.op} (k : a ⟶ b) :
    forwardIndex F G x a ⟶ forwardIndex F G x b := by
  refine StructuredArrow.homMk ((snd F G).toFunctor.op.map k.right) ?_
  apply Quiver.Hom.unop_inj
  change G.map (sndMap k.right.unop) ≫
      ((comparisonIsoApp a.right.unop).inv ≫ F.map a.hom.unop) =
    (comparisonIsoApp b.right.unop).inv ≫ F.map b.hom.unop
  have hn : G.map (sndMap k.right.unop) ≫ (comparisonIsoApp a.right.unop).inv =
      (comparisonIsoApp b.right.unop).inv ≫ F.map (fstMap k.right.unop) := by
    apply (Iso.eq_inv_comp (comparisonIsoApp b.right.unop)).2
    have h := comparisonIsoApp.naturality F G k.right.unop
    change F.map (fstMap k.right.unop) ≫ (comparisonIsoApp a.right.unop).hom =
      (comparisonIsoApp b.right.unop).hom ≫ G.map (sndMap k.right.unop) at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hn, Category.assoc, ← F.toFunctor.map_comp]
  exact congrArg (fun q ↦ (comparisonIsoApp b.right.unop).inv ≫ F.map q)
    (congrArg Quiver.Hom.unop (StructuredArrow.w k))

/-- Reversing an original index and then projecting forward recovers its arrow. -/
theorem forwardIndex_reverseIndex (x : X.obj)
    (a : StructuredArrow (op (F.obj x)) G.toFunctor.op) :
    forwardIndex F G x (reverseIndex F G x a) = a := by
  obtain ⟨y, a, rfl⟩ := a.mk_surjective
  change StructuredArrow.mk
    ((CostructuredArrow.reverseComparison G F x
        (CategoryTheory.CostructuredArrow.mk a.unop)).hom ≫
      F.map (CostructuredArrow.reverseArrow G F x
        (CategoryTheory.CostructuredArrow.mk a.unop))).op = StructuredArrow.mk a
  rw [CostructuredArrow.reverseComparison_fac]
  rfl

/-- The Cartesian unit compares a reverse-forward index to the original one;
its second coefficient map is the identity. -/
def reverseForwardIndexMap (x : X.obj)
    (a : StructuredArrow (op x) (fst F G).toFunctor.op) :
    reverseIndex F G x (forwardIndex F G x a) ⟶ a := by
  let b : CostructuredArrow.source G F x :=
    CategoryTheory.CostructuredArrow.mk (Y := (swap F G).obj a.right.unop) a.hom.unop
  refine StructuredArrow.homMk
    ((swap G F).map (CostructuredArrow.unitPairIso G F x b).hom).op ?_
  apply Quiver.Hom.unop_inj
  exact CostructuredArrow.unitSecondIso_fac G F x b

/-- Forward transport reads each family at the explicit forward comma index. -/
def forwardLimit (x : X.obj) [HasLimit (originalDiagram F G P x)]
    [HasLimit (changedDiagram F G P x)] :
    limit (originalDiagram F G P x) ⟶ limit (changedDiagram F G P x) :=
  limit.lift (changedDiagram F G P x)
    { pt := limit (originalDiagram F G P x)
      π := { app a := limit.π (originalDiagram F G P x) (forwardIndex F G x a)
             naturality := by
               intro a b k
               have h := limit.w (originalDiagram F G P x) (forwardIndexMap F G x k)
               change limit.π (originalDiagram F G P x) (forwardIndex F G x a) ≫
                   P.map ((snd F G).toFunctor.op.map k.right) = _ at h
               change (𝟙 _) ≫ _ = _
               rw [Category.id_comp]
               exact h.symm } }

/-- Reading first at a reverse index and then at a forward index is the identity. -/
theorem forwardLimit_reverseLimit (x : X.obj)
    [HasLimit (originalDiagram F G P x)] [HasLimit (changedDiagram F G P x)] :
    forwardLimit F G P x ≫ reverseLimit F G P x = 𝟙 _ := by
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, reverseLimit, forwardLimit, limit.lift_π, Category.id_comp]
  have hw : (forwardIndex F G x (reverseIndex F G x a)).hom = a.hom := by
    change ((CostructuredArrow.reverseComparison G F x
        (CategoryTheory.CostructuredArrow.mk a.hom.unop)).hom ≫
      F.map (CostructuredArrow.reverseArrow G F x
        (CategoryTheory.CostructuredArrow.mk a.hom.unop))).op = a.hom
    rw [CostructuredArrow.reverseComparison_fac]
    rfl
  let k : a ⟶ forwardIndex F G x (reverseIndex F G x a) :=
    StructuredArrow.homMk (𝟙 a.right) (by
      change a.hom ≫ G.toFunctor.op.map (𝟙 a.right) = _
      rw [G.toFunctor.op.map_id, Category.comp_id]
      exact hw.symm)
  have h := limit.w (originalDiagram F G P x) k
  change limit.π (originalDiagram F G P x) a ≫ P.map (𝟙 a.right) = _ at h
  have hp : P.map (𝟙 a.right) = 𝟙 _ := P.map_id a.right
  rw [hp] at h
  exact h.symm.trans (Category.comp_id _)

/-- The Cartesian unit identifies the other composite on compatible families. -/
theorem reverseLimit_forwardLimit (x : X.obj)
    [HasLimit (originalDiagram F G P x)] [HasLimit (changedDiagram F G P x)] :
    reverseLimit F G P x ≫ forwardLimit F G P x = 𝟙 _ := by
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, reverseLimit, forwardLimit, limit.lift_π, Category.id_comp]
  have h := limit.w (changedDiagram F G P x) (reverseForwardIndexMap F G x a)
  change limit.π (changedDiagram F G P x)
      (reverseIndex F G x (forwardIndex F G x a)) ≫
        P.map (𝟙 ((snd F G).toFunctor.op.obj a.right)) = _ at h
  have hp : P.map (𝟙 ((snd F G).toFunctor.op.obj a.right)) = 𝟙 _ := P.map_id _
  rw [hp] at h
  exact (Category.comp_id _).symm.trans h

/-- The ordinary base-change map stores the actual forward compatible-section map. -/
def forwardComponent (x : X.obj) :
    (G.toFunctor.op.ran.obj P).obj (op (F.obj x)) ⟶
      ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).obj (op x) :=
  (G.toFunctor.op.ranObjObjIsoLimit P (op (F.obj x))).hom ≫
    forwardLimit F G P x ≫
    ((fst F G).toFunctor.op.ranObjObjIsoLimit ((snd F G).toFunctor.op ⋙ P) (op x)).inv

/-- Evaluation of the forward comparison is restriction at its specified comma index. -/
theorem forwardComponent_π (x : X.obj)
    (a : StructuredArrow (op x) (fst F G).toFunctor.op) :
    forwardComponent F G P x ≫
        ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).map a.hom ≫
          ((fst F G).toFunctor.op.ranCounit.app ((snd F G).toFunctor.op ⋙ P)).app a.right =
      (G.toFunctor.op.ran.obj P).map (forwardIndex F G x a).hom ≫
        (G.toFunctor.op.ranCounit.app P).app (forwardIndex F G x a).right := by
  simp only [forwardComponent, Category.assoc, Functor.ranObjObjIsoLimit_inv_π,
    forwardLimit, limit.lift_π, Functor.ranObjObjIsoLimit_hom_π]

/-- The forward compatible-family formula commutes with restriction in the base object. -/
theorem forwardComponent_naturality {x y : X.objᵒᵖ} (k : x ⟶ y) :
    (F.toFunctor.op ⋙ G.toFunctor.op.ran.obj P).map k ≫ forwardComponent F G P y.unop =
      forwardComponent F G P x.unop ≫
        ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).map k := by
  apply (cancel_mono
    ((fst F G).toFunctor.op.ranObjObjIsoLimit ((snd F G).toFunctor.op ⋙ P) y).hom).1
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, Functor.ranObjObjIsoLimit_hom_π, Functor.comp_map]
  rw [forwardComponent_π]
  rw [← Category.assoc
    (((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).map k)
    (((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).map a.hom) _,
    ← Functor.map_comp]
  have h := forwardComponent_π F G P x.unop (StructuredArrow.mk (k ≫ a.hom))
  change forwardComponent F G P x.unop ≫
      ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).map (k ≫ a.hom) ≫
        ((fst F G).toFunctor.op.ranCounit.app ((snd F G).toFunctor.op ⋙ P)).app a.right = _ at h
  rw [h]
  rw [← Category.assoc, ← Functor.map_comp]
  congr 2
  apply Quiver.Hom.unop_inj
  change ((comparisonIsoApp a.right.unop).inv ≫ F.map a.hom.unop) ≫ F.map k.unop =
    (comparisonIsoApp a.right.unop).inv ≫ F.map (a.hom.unop ≫ k.unop)
  rw [F.toFunctor.map_comp, Category.assoc]

/-- The Kan counit formula uniquely characterizes the specified forward section transport. -/
theorem eq_forwardComponent
    (M : F.toFunctor.op ⋙ G.toFunctor.op.ran.obj P ⟶
      (fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P))
    (hM : ∀ a : (PseudoPullback F G).objᵒᵖ,
      M.app ((fst F G).toFunctor.op.obj a) ≫
          ((fst F G).toFunctor.op.ranCounit.app ((snd F G).toFunctor.op ⋙ P)).app a =
        (G.toFunctor.op.ran.obj P).map (comparisonIsoApp a.unop).inv.op ≫
          (G.toFunctor.op.ranCounit.app P).app ((snd F G).toFunctor.op.obj a))
    (x : X.obj) : M.app (op x) = forwardComponent F G P x := by
  apply (cancel_mono
    ((fst F G).toFunctor.op.ranObjObjIsoLimit ((snd F G).toFunctor.op ⋙ P) (op x)).hom).1
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, Functor.ranObjObjIsoLimit_hom_π]
  rw [← Category.assoc (M.app (op x)) _ _, ← M.naturality a.hom,
    Category.assoc, hM, forwardComponent_π, ← Category.assoc, Functor.comp_map,
    ← Functor.map_comp]
  rfl

/-- The actual forward and reverse section maps are mutually inverse. -/
def componentIso (x : X.obj) :
    (G.toFunctor.op.ran.obj P).obj (op (F.obj x)) ≅
      ((fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P)).obj (op x) where
  hom := forwardComponent F G P x
  inv := reverseComponent F G P x
  hom_inv_id := by
    simp only [forwardComponent, reverseComponent, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (forwardLimit F G P x) (reverseLimit F G P x) _,
      forwardLimit_reverseLimit, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    simp only [forwardComponent, reverseComponent, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (reverseLimit F G P x) (forwardLimit F G P x) _,
      reverseLimit_forwardLimit, Category.id_comp, Iso.hom_inv_id]

/-- Base change on presheaves, with both maps given by the displayed comma-index formulas. -/
def presheafIso :
    F.toFunctor.op ⋙ G.toFunctor.op.ran.obj P ≅
      (fst F G).toFunctor.op.ran.obj ((snd F G).toFunctor.op ⋙ P) :=
  NatIso.ofComponents (fun x ↦ componentIso F G P x.unop)
    (fun k ↦ forwardComponent_naturality F G P k)

end CategoryTheory.BasedCategory.PseudoPullback.RightKanBaseChange
