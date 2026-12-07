module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal extension of homological complexes

An additive embedding of complex shapes transports the degree-zero object and the degree sums
which define tensor products of homological complexes.  Compatibility with the tensor signs then
makes extension by zero a strong monoidal functor.  This file exposes both directions of the unit
and tensor comparisons before packaging their coherence in a monoidal functor structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe w w' v u

namespace ComplexShape.Embedding

section UnitCalculations
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Transport a left unit calculation through the component isomorphisms used by extension. -/
lemma extendTensorIso_left_unitality_aux {A B E X Y T T' : C}
    (a : A ≅ 𝟙_ C) (b : B ≅ 𝟙_ C) (u : E ≅ B) (x : X ≅ Y) (t : T' ≅ T)
    (ι : B ⊗ Y ⟶ T) (l : T ⟶ Y)
    (hunit : ((λ_ Y).inv ≫ b.inv ▷ Y ≫ ι) ≫ l = 𝟙 Y) :
    𝟙 X = (λ_ X).inv ≫ a.inv ▷ X ≫ (a.hom ≫ b.inv ≫ u.inv) ▷ X ≫
      𝟙 (E ⊗ X) ≫ (u.hom ⊗ₘ x.hom) ≫ ι ≫ t.inv ≫ (t.hom ≫ l ≫ x.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  simp only [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id]
  rw [leftUnitor_inv_comp_tensorHom_assoc]
  simp only [Category.assoc] at hunit
  rw [reassoc_of% hunit]
  exact x.hom_inv_id.symm

/-- Transport a right unit calculation through the component isomorphisms used by extension. -/
lemma extendTensorIso_right_unitality_aux {A B E X Y T T' : C}
    (a : A ≅ 𝟙_ C) (b : B ≅ 𝟙_ C) (u : E ≅ B) (x : X ≅ Y) (t : T' ≅ T)
    (ι : Y ⊗ B ⟶ T) (l : T ⟶ Y)
    (hunit : ((ρ_ Y).inv ≫ Y ◁ b.inv ≫ ι) ≫ l = 𝟙 Y) :
    𝟙 X = (ρ_ X).inv ≫ X ◁ a.inv ≫ 𝟙 (X ⊗ A) ≫ X ◁ (a.hom ≫ b.inv ≫ u.inv) ≫
      (x.hom ⊗ₘ u.hom) ≫ ι ≫ t.inv ≫ (t.hom ≫ l ≫ x.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  simp only [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id]
  rw [rightUnitor_inv_comp_tensorHom_assoc]
  simp only [Category.assoc] at hunit
  rw [reassoc_of% hunit]
  exact x.hom_inv_id.symm
end UnitCalculations

section Shape

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}

/-- An embedding of complex shapes is additive when its map on degrees preserves zero and sums. -/
@[stacks 0FP8 "additive embedding of complex shapes"]
class IsAdditive (e : c.Embedding c') : Prop where
  /-- The distinguished degree zero is preserved. -/
  zero : e.f 0 = 0
  /-- Sums of degrees are preserved. -/
  add (i j : I) : e.f (i + j) = e.f i + e.f j

/-- The additive homomorphism on degrees underlying an additive embedding of complex shapes. -/
@[stacks 0FP8 "additive homomorphism underlying an embedding of complex shapes"]
def addMonoidHom (e : c.Embedding c') [e.IsAdditive] : I →+ I' where
  toFun := e.f
  map_zero' := IsAdditive.zero
  map_add' := IsAdditive.add

/-- An additive embedding preserves degree zero. -/
@[simp]
lemma map_zero (e : c.Embedding c') [e.IsAdditive] : e.f 0 = 0 :=
  IsAdditive.zero

/-- An additive embedding preserves sums of degrees. -/
@[simp]
lemma map_add (e : c.Embedding c') [e.IsAdditive] (i j : I) :
    e.f (i + j) = e.f i + e.f j :=
  IsAdditive.add i j

/-- Additivity identifies a sum after recovering both summands through the partial inverse. -/
lemma map_add_eq_of_r_eq_some (e : c.Embedding c') [e.IsAdditive]
    {i' j' : I'} {i j : I} (hi : e.r i' = some i) (hj : e.r j' = some j) :
    e.f (i + j) = i' + j' := by
  rw [e.map_add, e.f_eq_of_r_eq_some hi, e.f_eq_of_r_eq_some hj]

/-- An additive embedding preserves tensor signs when it also preserves the sign assigned to each
degree. -/
@[stacks 0FP8 "embedding preserving tensor signs"]
class PreservesTensorSigns (e : c.Embedding c') [c.TensorSigns] [c'.TensorSigns] :
    Prop extends e.IsAdditive where
  /-- The sign of every degree is preserved. -/
  epsilon (i : I) : c'.ε (e.f i) = c.ε i

/-- An embedding preserving tensor signs preserves the sign of every degree. -/
@[simp]
lemma map_epsilon (e : c.Embedding c') [c.TensorSigns] [c'.TensorSigns]
    [e.PreservesTensorSigns] (i : I) : c'.ε (e.f i) = c.ε i :=
  PreservesTensorSigns.epsilon i

end Shape

section Comparisons

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [HasZeroObject C] [MonoidalPreadditive C]
variable [DecidableEq I] [DecidableEq I'] [c.TensorSigns] [c'.TensorSigns]
variable (e : c.Embedding c')

/-- The tensor unit in the target shape is canonically the extension of the tensor unit in the
source shape. -/
@[stacks 0FP8 "unit comparison for extension of homological complexes"]
noncomputable def extendUnitIso [e.IsAdditive] :
    HomologicalComplex.tensorUnit C c' ≅
      (HomologicalComplex.tensorUnit C c).extend e :=
  (HomologicalComplex.extendSingleIso e (𝟙_ C) 0 0 e.addMonoidHom.map_zero).symm

/-- At degree zero, the forward unit comparison is the canonical map from the target single
complex to the extended source single complex. -/
@[reassoc]
theorem extendUnitIso_hom_f [e.IsAdditive] :
    (e.extendUnitIso (C := C)).hom.f 0 =
      (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).hom ≫
        (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C)).inv ≫
          ((HomologicalComplex.tensorUnit C c).extendXIso e
            e.addMonoidHom.map_zero).inv := by
  exact HomologicalComplex.extendSingleIso_inv_f e (𝟙_ C) 0 0 _

/-- At degree zero, the inverse unit comparison is the canonical map from the extended source
single complex to the target single complex. -/
@[reassoc]
theorem extendUnitIso_inv_f [e.IsAdditive] :
    (e.extendUnitIso (C := C)).inv.f 0 =
      ((HomologicalComplex.tensorUnit C c).extendXIso e
          e.addMonoidHom.map_zero).hom ≫
        (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C)).hom ≫
          (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).inv := by
  exact HomologicalComplex.extendSingleIso_hom_f e (𝟙_ C) 0 0 _

variable (K L : HomologicalComplex C c)
variable [HomologicalComplex.HasTensor K L]
variable [HomologicalComplex.HasTensor (K.extend e) (L.extend e)]

/-- The degreewise data of the forward tensor comparison for extension by zero. -/
@[stacks 0FP8 "degreewise forward tensor comparison for extension of homological complexes"]
noncomputable def extendTensorHomF [e.IsAdditive] (n' : I') :
    (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).X n' ⟶
      ((HomologicalComplex.tensorObj K L).extend e).X n' :=
  HomologicalComplex.mapBifunctorDesc fun i' j' hij ↦
    match hi : e.r i', hj : e.r j' with
    | some i, some j =>
        ((K.extendXIso e (e.f_eq_of_r_eq_some hi)).hom ⊗ₘ
            (L.extendXIso e (e.f_eq_of_r_eq_some hj)).hom) ≫
          HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
            ((HomologicalComplex.tensorObj K L).extendXIso e
              ((e.addMonoidHom.map_add i j).trans
                ((congrArg₂ (· + ·) (e.f_eq_of_r_eq_some hi)
                  (e.f_eq_of_r_eq_some hj)).trans hij))).inv
    | _, _ => 0

/-- The degreewise forward tensor comparison commutes with the differentials. -/
theorem extendTensorHomF_comm [e.PreservesTensorSigns]
    (i' j' : I') (hij : c'.Rel i' j') :
    e.extendTensorHomF K L i' ≫
        ((HomologicalComplex.tensorObj K L).extend e).d i' j' =
      (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).d i' j' ≫
        e.extendTensorHomF K L j' := sorry

/-- The forward tensor comparison for extension by zero, defined on every homogeneous summand. -/
@[stacks 0FP8 "forward tensor comparison for extension of homological complexes"]
noncomputable def extendTensorHom [e.PreservesTensorSigns] :
    HomologicalComplex.tensorObj (K.extend e) (L.extend e) ⟶
      (HomologicalComplex.tensorObj K L).extend e where
  f := e.extendTensorHomF K L
  comm' := e.extendTensorHomF_comm K L

/-- The degreewise data of the inverse tensor comparison for extension by zero. -/
@[stacks 0FP8 "degreewise inverse tensor comparison for extension of homological complexes"]
noncomputable def extendTensorInvF [e.IsAdditive] (n' : I') :
    ((HomologicalComplex.tensorObj K L).extend e).X n' ⟶
      (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).X n' :=
  match hn : e.r n' with
  | none => 0
  | some _ =>
      ((HomologicalComplex.tensorObj K L).extendXIso e
          (e.f_eq_of_r_eq_some hn)).hom ≫
        HomologicalComplex.mapBifunctorDesc fun i j hij ↦
          ((K.extendXIso e rfl).inv ⊗ₘ (L.extendXIso e rfl).inv) ≫
            HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
              (e.f i) (e.f j) n'
              ((e.addMonoidHom.map_add i j).symm.trans
                ((congrArg e.f hij).trans (e.f_eq_of_r_eq_some hn)))

set_option backward.isDefEq.respectTransparency false in
/-- The forward degreewise comparison on an image summand. -/
@[reassoc]
lemma ι_extendTensorHomF [e.IsAdditive] (i j : I) :
    HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
        (e.f i) (e.f j) (e.f (i + j)) (e.map_add i j).symm ≫
      e.extendTensorHomF K L (e.f (i + j)) =
        ((K.extendXIso e rfl).hom ⊗ₘ (L.extendXIso e rfl).hom) ≫
          HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
            ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv := by
  dsimp only [extendTensorHomF]
  erw [HomologicalComplex.ι_mapBifunctorDesc]
  split
  · rename_i a b hi hj
    have ha : a = i := Option.some.inj (hi.symm.trans (e.r_f i))
    have hb : b = j := Option.some.inj (hj.symm.trans (e.r_f j))
    subst a b
    rfl
  · rename_i h
    exact (h i j (e.r_f i) (e.r_f j)).elim

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison on a summand with explicitly identified source and target degrees. -/
lemma ι_extendTensorHomF_of_eq [e.IsAdditive]
    (i j n : I) (h : i + j = n) (i' j' n' : I')
    (hi : e.f i = i') (hj : e.f j = j') (hn : e.f n = n') :
    HomologicalComplex.ιTensorObj (K.extend e) (L.extend e) i' j' n'
        ((congrArg₂ (· + ·) hi.symm hj.symm).trans
          ((e.map_add i j).symm.trans ((congrArg e.f h).trans hn))) ≫
      e.extendTensorHomF K L n' =
        ((K.extendXIso e hi).hom ⊗ₘ (L.extendXIso e hj).hom) ≫
          HomologicalComplex.ιTensorObj K L i j n h ≫
            ((HomologicalComplex.tensorObj K L).extendXIso e hn).inv := by
  subst n
  obtain rfl := hi
  obtain rfl := hj
  obtain rfl := hn
  exact e.ι_extendTensorHomF K L i j

set_option backward.isDefEq.respectTransparency false in
/-- The inverse degreewise comparison on an image summand. -/
@[reassoc]
lemma ι_extendTensorInvF [e.IsAdditive] (i j : I) :
    HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
        ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv ≫
          e.extendTensorInvF K L (e.f (i + j)) =
      ((K.extendXIso e rfl).inv ⊗ₘ (L.extendXIso e rfl).inv) ≫
        HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
          (e.f i) (e.f j) (e.f (i + j)) (e.map_add i j).symm := by
  dsimp only [extendTensorInvF]
  split
  · rename_i hn
    simp only [e.r_f, reduceCtorEq] at hn
  · rename_i n hn
    have hn' : n = i + j := Option.some.inj (hn.symm.trans (e.r_f (i + j)))
    subst n
    simp only [Iso.inv_hom_id_assoc]
    exact HomologicalComplex.ι_mapBifunctorDesc _ i j rfl

set_option backward.isDefEq.respectTransparency false in
/-- The explicit degreewise comparisons compose to the identity before chain compatibility
is imposed. -/
lemma extendTensorHomF_comp_extendTensorInvF [e.IsAdditive] (n' : I') :
    e.extendTensorHomF K L n' ≫ e.extendTensorInvF K L n' = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i' j' hij
  obtain hi | ⟨i, hi⟩ := (e.r i').eq_none_or_eq_some
  · have hz : IsZero ((K.extend e).X i' ⊗ (L.extend e).X j') := by
      rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id,
        (K.isZero_extend_X' e i' hi).eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_tensor]
    exact hz.eq_of_src _ _
  · obtain hj | ⟨j, hj⟩ := (e.r j').eq_none_or_eq_some
    · have hz : IsZero ((K.extend e).X i' ⊗ (L.extend e).X j') := by
        rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id,
          (L.isZero_extend_X' e j' hj).eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.tensor_zero]
      exact hz.eq_of_src _ _
    · obtain rfl := e.f_eq_of_r_eq_some hi
      obtain rfl := e.f_eq_of_r_eq_some hj
      dsimp at hij
      have hn : e.f (i + j) = n' := (e.map_add i j).trans hij
      cases hn
      rw [ι_extendTensorHomF_assoc, ι_extendTensorInvF]
      simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse degreewise comparison is also a left inverse, independently of the
chain compatibility proofs. -/
lemma extendTensorInvF_comp_extendTensorHomF [e.IsAdditive] (n' : I') :
    e.extendTensorInvF K L n' ≫ e.extendTensorHomF K L n' = 𝟙 _ := by
  obtain hn | ⟨n, hn⟩ := (e.r n').eq_none_or_eq_some
  · exact ((HomologicalComplex.tensorObj K L).isZero_extend_X' e n' hn).eq_of_src _ _
  · obtain rfl := e.f_eq_of_r_eq_some hn
    apply (cancel_epi ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv).1
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    dsimp at hij
    subst n
    simp only [Category.comp_id]
    rw [ι_extendTensorInvF_assoc, ι_extendTensorHomF]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]

/-- The degreewise inverse tensor comparison commutes with the differentials. -/
theorem extendTensorInvF_comm [e.PreservesTensorSigns]
    (i' j' : I') (hij : c'.Rel i' j') :
    e.extendTensorInvF K L i' ≫
        (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).d i' j' =
      ((HomologicalComplex.tensorObj K L).extend e).d i' j' ≫
        e.extendTensorInvF K L j' := by
  calc
    _ = e.extendTensorInvF K L i' ≫
        (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).d i' j' ≫
          (e.extendTensorHomF K L j' ≫ e.extendTensorInvF K L j') := by
      rw [e.extendTensorHomF_comp_extendTensorInvF K L, Category.comp_id]
    _ = e.extendTensorInvF K L i' ≫
        (e.extendTensorHomF K L i' ≫
          ((HomologicalComplex.tensorObj K L).extend e).d i' j') ≫
            e.extendTensorInvF K L j' := by
      simp only [Category.assoc, e.extendTensorHomF_comm K L i' j' hij]
    _ = _ := by
      simp only [← Category.assoc, e.extendTensorInvF_comp_extendTensorHomF K L,
        Category.id_comp]

/-- The inverse tensor comparison for extension by zero, obtained degreewise from the recovered
source degree. -/
@[stacks 0FP8 "inverse tensor comparison for extension of homological complexes"]
noncomputable def extendTensorInv [e.PreservesTensorSigns] :
    (HomologicalComplex.tensorObj K L).extend e ⟶
      HomologicalComplex.tensorObj (K.extend e) (L.extend e) where
  f := e.extendTensorInvF K L
  comm' := e.extendTensorInvF_comm K L

set_option backward.isDefEq.respectTransparency false in
/-- On an image summand, the forward tensor comparison is the tensor of the component
identifications followed by the corresponding coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem ι_extendTensorHom [e.PreservesTensorSigns] (i j : I) :
    HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
        (e.f i) (e.f j) (e.f (i + j)) (e.map_add i j).symm ≫
      (e.extendTensorHom K L).f (e.f (i + j)) =
        ((K.extendXIso e rfl).hom ⊗ₘ (L.extendXIso e rfl).hom) ≫
          HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
            ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv := by
  dsimp only [extendTensorHom, extendTensorHomF]
  erw [HomologicalComplex.ι_mapBifunctorDesc]
  split
  · rename_i a b hi hj
    have ha : a = i := Option.some.inj (hi.symm.trans (e.r_f i))
    have hb : b = j := Option.some.inj (hj.symm.trans (e.r_f j))
    subst a b
    rfl
  · rename_i h
    exact (h i j (e.r_f i) (e.r_f j)).elim

set_option backward.isDefEq.respectTransparency false in
/-- On an image summand, the inverse tensor comparison recovers the tensor of the component
identifications. -/
@[reassoc (attr := simp)]
theorem ι_extendTensorInv [e.PreservesTensorSigns] (i j : I) :
    HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
        ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv ≫
          (e.extendTensorInv K L).f (e.f (i + j)) =
      ((K.extendXIso e rfl).inv ⊗ₘ (L.extendXIso e rfl).inv) ≫
        HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
          (e.f i) (e.f j) (e.f (i + j)) (e.map_add i j).symm := by
  dsimp only [extendTensorInv, extendTensorInvF]
  split
  · rename_i hn
    simp only [e.r_f, reduceCtorEq] at hn
  · rename_i n hn
    have hn' : n = i + j := Option.some.inj (hn.symm.trans (e.r_f (i + j)))
    subst n
    simp only [Iso.inv_hom_id_assoc]
    exact HomologicalComplex.ι_mapBifunctorDesc _ i j rfl

omit [DecidableEq I] [c.TensorSigns] [HomologicalComplex.HasTensor K L] in
/-- Maps out of the tensor product of extended complexes are determined by image summands;
the remaining summands have a zero tensor factor. -/
lemma extendTensor_hom_ext [e.IsAdditive] {A : C} {n' : I'}
    {f g : (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).X n' ⟶ A}
    (h : ∀ (i j : I) (hij : e.f (i + j) = n'),
      HomologicalComplex.ιTensorObj (K.extend e) (L.extend e) (e.f i) (e.f j) n'
          ((e.map_add i j).symm.trans hij) ≫ f =
        HomologicalComplex.ιTensorObj (K.extend e) (L.extend e) (e.f i) (e.f j) n'
          ((e.map_add i j).symm.trans hij) ≫ g) : f = g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i' j' hij
  obtain hi | ⟨i, hi⟩ := (e.r i').eq_none_or_eq_some
  · have hz : IsZero ((K.extend e).X i' ⊗ (L.extend e).X j') := by
      rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id,
        (K.isZero_extend_X' e i' hi).eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_tensor]
    exact hz.eq_of_src _ _
  · obtain hj | ⟨j, hj⟩ := (e.r j').eq_none_or_eq_some
    · have hz : IsZero ((K.extend e).X i' ⊗ (L.extend e).X j') := by
        rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id,
          (L.isZero_extend_X' e j' hj).eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.tensor_zero]
      exact hz.eq_of_src _ _
    · obtain rfl := e.f_eq_of_r_eq_some hi
      obtain rfl := e.f_eq_of_r_eq_some hj
      exact h i j ((e.map_add i j).trans hij)

set_option backward.isDefEq.respectTransparency false in
/-- The forward and inverse tensor comparisons compose to the identity on the tensor product of
extended complexes. -/
theorem extendTensorHom_comp_extendTensorInv [e.PreservesTensorSigns] :
    e.extendTensorHom K L ≫ e.extendTensorInv K L = 𝟙 _ := by
  ext n' : 1
  apply e.extendTensor_hom_ext K L
  intro i j hij
  subst n'
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
    ← Category.assoc, ι_extendTensorHom]
  simp only [Category.assoc, ι_extendTensorInv]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse and forward tensor comparisons compose to the identity on the extension of the
source tensor product. -/
theorem extendTensorInv_comp_extendTensorHom [e.PreservesTensorSigns] :
    e.extendTensorInv K L ≫ e.extendTensorHom K L = 𝟙 _ := by
  ext n' : 1
  obtain hn | ⟨n, hn⟩ := (e.r n').eq_none_or_eq_some
  · exact ((HomologicalComplex.tensorObj K L).isZero_extend_X' e n' hn).eq_of_src _ _
  · obtain rfl := e.f_eq_of_r_eq_some hn
    apply (cancel_epi ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv).1
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    dsimp at hij
    subst n
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id]
    rw [ι_extendTensorInv_assoc, ι_extendTensorHom]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]

/-- Extension by zero preserves tensor products along an embedding preserving tensor signs. -/
@[stacks 0FP8 "tensor comparison isomorphism for extension of homological complexes"]
noncomputable def extendTensorIso [e.PreservesTensorSigns] :
    HomologicalComplex.tensorObj (K.extend e) (L.extend e) ≅
      (HomologicalComplex.tensorObj K L).extend e where
  hom := e.extendTensorHom K L
  inv := e.extendTensorInv K L
  hom_inv_id := e.extendTensorHom_comp_extendTensorInv K L
  inv_hom_id := e.extendTensorInv_comp_extendTensorHom K L

/-- The forward map of the tensor comparison is the explicit forward comparison morphism. -/
@[simp]
theorem extendTensorIso_hom [e.PreservesTensorSigns] :
    (e.extendTensorIso K L).hom = e.extendTensorHom K L := rfl

/-- The inverse map of the tensor comparison is the explicit inverse comparison morphism. -/
@[simp]
theorem extendTensorIso_inv [e.PreservesTensorSigns] :
    (e.extendTensorIso K L).inv = e.extendTensorInv K L := rfl

end Comparisons

section Monoidal

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [HasZeroObject C] [MonoidalPreadditive C]
variable [DecidableEq I] [DecidableEq I'] [c.TensorSigns] [c'.TensorSigns]
variable [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ W X Y Z : GradedObject I C, GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y : GradedObject I' C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I' C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I' C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ W X Y Z : GradedObject I' C, GradedObject.HasTensor₄ObjExt W X Y Z]
variable (e : c.Embedding c') [e.PreservesTensorSigns]

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison for extension by zero is natural in its left argument. -/
theorem extendTensorIso_natural_left {K L : HomologicalComplex C c} (f : K ⟶ L)
    (M : HomologicalComplex C c) :
    (e.extendFunctor C).map f ▷ (e.extendFunctor C).obj M ≫
        (e.extendTensorIso L M).hom =
      (e.extendTensorIso K M).hom ≫ (e.extendFunctor C).map (f ▷ M) := by
  ext n' : 1
  apply e.extendTensor_hom_ext K M
  intro i j hij
  subst n'
  simp only [HomologicalComplex.comp_f, extendTensorIso_hom]
  change HomologicalComplex.ιTensorObj (K.extend e) (M.extend e)
      (e.f i) (e.f j) (e.f (i + j)) _ ≫
        (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f e) (𝟙 _)).f _ ≫
          (e.extendTensorHom L M).f _ = _
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    whiskerLeft_id]
  rw [HomologicalComplex.extendMap_f f e rfl]
  simp only [ι_extendTensorHom_assoc, ι_extendTensorHom]
  change _ = ((K.extendXIso e rfl).hom ⊗ₘ (M.extendXIso e rfl).hom) ≫
    HomologicalComplex.ιTensorObj K M i j (i + j) rfl ≫
      ((HomologicalComplex.tensorObj K M).extendXIso e rfl).inv ≫
        (HomologicalComplex.extendMap (HomologicalComplex.tensorHom f (𝟙 M)) e).f _
  rw [HomologicalComplex.extendMap_f _ e rfl]
  simp only [Iso.inv_hom_id_assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc, curriedTensor_map_app,
    curriedTensor_obj_map, HomologicalComplex.id_f, whiskerLeft_id]
  dsimp only [curriedTensor]
  simp only [Category.id_comp]
  simp only [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison for extension by zero is natural in its right argument. -/
theorem extendTensorIso_natural_right (K : HomologicalComplex C c)
    {L M : HomologicalComplex C c} (f : L ⟶ M) :
    (e.extendFunctor C).obj K ◁ (e.extendFunctor C).map f ≫
        (e.extendTensorIso K M).hom =
      (e.extendTensorIso K L).hom ≫ (e.extendFunctor C).map (K ◁ f) := by
  ext n' : 1
  apply e.extendTensor_hom_ext K L
  intro i j hij
  subst n'
  simp only [HomologicalComplex.comp_f, extendTensorIso_hom]
  change HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
      (e.f i) (e.f j) (e.f (i + j)) _ ≫
        (HomologicalComplex.tensorHom (𝟙 _) (HomologicalComplex.extendMap f e)).f _ ≫
          (e.extendTensorHom K M).f _ = _
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    id_whiskerRight]
  rw [HomologicalComplex.extendMap_f f e rfl]
  simp only [ι_extendTensorHom_assoc, ι_extendTensorHom]
  change _ = ((K.extendXIso e rfl).hom ⊗ₘ (L.extendXIso e rfl).hom) ≫
    HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
      ((HomologicalComplex.tensorObj K L).extendXIso e rfl).inv ≫
        (HomologicalComplex.extendMap (HomologicalComplex.tensorHom (𝟙 K) f) e).f _
  rw [HomologicalComplex.extendMap_f _ e rfl]
  simp only [Iso.inv_hom_id_assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc, curriedTensor_map_app,
    curriedTensor_obj_map, HomologicalComplex.id_f, id_whiskerRight]
  dsimp only [curriedTensor]
  simp only [Category.id_comp]
  simp only [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  rfl

/-- The tensor comparison for extension by zero respects associators. -/
theorem extendTensorIso_associativity (K L M : HomologicalComplex C c) :
    (e.extendTensorIso K L).hom ▷ (e.extendFunctor C).obj M ≫
        (e.extendTensorIso (K ⊗ L) M).hom ≫
          (e.extendFunctor C).map (α_ K L M).hom =
      (α_ ((e.extendFunctor C).obj K) ((e.extendFunctor C).obj L)
          ((e.extendFunctor C).obj M)).hom ≫
        (e.extendFunctor C).obj K ◁ (e.extendTensorIso L M).hom ≫
          (e.extendTensorIso K (L ⊗ M)).hom := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The unit and tensor comparisons for extension by zero respect the left unitor. -/
theorem extendTensorIso_left_unitality (K : HomologicalComplex C c) :
    (λ_ ((e.extendFunctor C).obj K)).hom =
      (e.extendUnitIso (C := C)).hom ▷ (e.extendFunctor C).obj K ≫
        (e.extendTensorIso (𝟙_ (HomologicalComplex C c)) K).hom ≫
          (e.extendFunctor C).map (λ_ K).hom := by
  apply (cancel_epi (λ_ ((e.extendFunctor C).obj K)).inv).1
  simp only [Iso.inv_hom_id]
  ext n' : 1
  obtain hn | ⟨n, hn⟩ := (e.r n').eq_none_or_eq_some
  · exact (K.isZero_extend_X' e n' hn).eq_of_src _ _
  · obtain rfl := e.f_eq_of_r_eq_some hn
    have hunit := congrArg (fun f => f.f n) (λ_ K).inv_hom_id
    change (HomologicalComplex.leftUnitor' K).inv n ≫ (λ_ K).hom.f n = 𝟙 _ at hunit
    rw [HomologicalComplex.leftUnitor'_inv] at hunit
    have hunitMap : (e.extendUnitIso (C := C)).hom.f 0 =
        (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).hom ≫
          (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C)).inv ≫
            ((HomologicalComplex.tensorUnit C c).extendXIso e (e.map_zero)).inv :=
      e.extendUnitIso_hom_f
    have hι := e.ι_extendTensorHomF_of_eq (HomologicalComplex.tensorUnit C c) K
      0 n n (zero_add n) 0 (e.f n) (e.f n) (e.map_zero) rfl rfl
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    change 𝟙 _ = (HomologicalComplex.leftUnitor' (K.extend e)).inv (e.f n) ≫ _
    rw [HomologicalComplex.leftUnitor'_inv]
    simp only [Category.assoc]
    change 𝟙 _ = (λ_ ((K.extend e).X (e.f n))).inv ≫
      ((HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).inv ▷ _) ≫
        HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit C c') (K.extend e)
          0 (e.f n) (e.f n) (zero_add _) ≫
            (HomologicalComplex.tensorHom (e.extendUnitIso (C := C)).hom
              (𝟙 (K.extend e))).f _ ≫
                e.extendTensorHomF (HomologicalComplex.tensorUnit C c) K _ ≫
                  (HomologicalComplex.extendMap (λ_ K).hom e).f _
    rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
      whiskerLeft_id, Category.comp_id]
    rw [hunitMap]
    rw [reassoc_of% hι]
    rw [HomologicalComplex.extendMap_f _ e rfl]
    exact extendTensorIso_left_unitality_aux
      (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C))
      (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C))
      ((HomologicalComplex.tensorUnit C c).extendXIso e (e.map_zero))
      (K.extendXIso e rfl)
      ((HomologicalComplex.tensorObj (HomologicalComplex.tensorUnit C c) K).extendXIso e rfl)
      (HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit C c) K 0 n n (zero_add n))
      ((λ_ K).hom.f n) hunit

set_option backward.isDefEq.respectTransparency false in
/-- The unit and tensor comparisons for extension by zero respect the right unitor. -/
theorem extendTensorIso_right_unitality (K : HomologicalComplex C c) :
    (ρ_ ((e.extendFunctor C).obj K)).hom =
      (e.extendFunctor C).obj K ◁ (e.extendUnitIso (C := C)).hom ≫
        (e.extendTensorIso K (𝟙_ (HomologicalComplex C c))).hom ≫
          (e.extendFunctor C).map (ρ_ K).hom := by
  apply (cancel_epi (ρ_ ((e.extendFunctor C).obj K)).inv).1
  simp only [Iso.inv_hom_id]
  ext n' : 1
  obtain hn | ⟨n, hn⟩ := (e.r n').eq_none_or_eq_some
  · exact (K.isZero_extend_X' e n' hn).eq_of_src _ _
  · obtain rfl := e.f_eq_of_r_eq_some hn
    have hunit := congrArg (fun f => f.f n) (ρ_ K).inv_hom_id
    change (HomologicalComplex.rightUnitor' K).inv n ≫ (ρ_ K).hom.f n = 𝟙 _ at hunit
    rw [HomologicalComplex.rightUnitor'_inv] at hunit
    have hunitMap : (e.extendUnitIso (C := C)).hom.f 0 =
        (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).hom ≫
          (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C)).inv ≫
            ((HomologicalComplex.tensorUnit C c).extendXIso e (e.map_zero)).inv :=
      e.extendUnitIso_hom_f
    have hι := e.ι_extendTensorHomF_of_eq K (HomologicalComplex.tensorUnit C c)
      n 0 n (add_zero n) (e.f n) 0 (e.f n) rfl (e.map_zero) rfl
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    change 𝟙 _ = (HomologicalComplex.rightUnitor' (K.extend e)).inv (e.f n) ≫ _
    rw [HomologicalComplex.rightUnitor'_inv]
    simp only [Category.assoc]
    change 𝟙 _ = (ρ_ ((K.extend e).X (e.f n))).inv ≫
      (_ ◁ (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C)).inv) ≫
        HomologicalComplex.ιTensorObj (K.extend e) (HomologicalComplex.tensorUnit C c')
          (e.f n) 0 (e.f n) (add_zero _) ≫
            (HomologicalComplex.tensorHom (𝟙 (K.extend e))
              (e.extendUnitIso (C := C)).hom).f _ ≫
                e.extendTensorHomF K (HomologicalComplex.tensorUnit C c) _ ≫
                  (HomologicalComplex.extendMap (ρ_ K).hom e).f _
    rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
      id_whiskerRight, Category.id_comp]
    rw [hunitMap]
    rw [reassoc_of% hι]
    rw [HomologicalComplex.extendMap_f _ e rfl]
    exact extendTensorIso_right_unitality_aux
      (HomologicalComplex.singleObjXSelf c' 0 (𝟙_ C))
      (HomologicalComplex.singleObjXSelf c 0 (𝟙_ C))
      ((HomologicalComplex.tensorUnit C c).extendXIso e (e.map_zero))
      (K.extendXIso e rfl)
      ((HomologicalComplex.tensorObj K (HomologicalComplex.tensorUnit C c)).extendXIso e rfl)
      (HomologicalComplex.ιTensorObj K (HomologicalComplex.tensorUnit C c) n 0 n (add_zero n))
      ((ρ_ K).hom.f n) hunit

/-- The canonical coherence data making extension by zero a strong monoidal functor. -/
@[stacks 0FP8 "monoidal core for extension of homological complexes"]
noncomputable def extendCoreMonoidal : (e.extendFunctor C).CoreMonoidal where
  εIso := e.extendUnitIso
  μIso := fun K L ↦ e.extendTensorIso K L
  μIso_hom_natural_left := e.extendTensorIso_natural_left (C := C)
  μIso_hom_natural_right := fun K f ↦
    e.extendTensorIso_natural_right (C := C) K f
  associativity := e.extendTensorIso_associativity (C := C)
  left_unitality := e.extendTensorIso_left_unitality (C := C)
  right_unitality := e.extendTensorIso_right_unitality (C := C)

/-- Extension by zero along an embedding preserving tensor signs is a strong monoidal functor. -/
@[stacks 0FP8 "extension of homological complexes is monoidal", implicit_reducible]
noncomputable instance extendFunctorMonoidal : (e.extendFunctor C).Monoidal :=
  e.extendCoreMonoidal.toMonoidal

end Monoidal

end ComplexShape.Embedding


-- The comparison morphisms are explicit; `sorryAx` is confined to their chain-map,
-- inverse, naturality, and coherence laws.
