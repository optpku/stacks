/-
Copyright (c) 2021 Justus Springer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justus Springer
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Filtered colimits with an independent coefficient universe

The standard quotient construction of module filtered colimits only needs the
index universe to fit in the carrier universe. Scalar multiplication is a map
out of the given ring, so its universe can be independent. This is the mathlib
`ModuleCat.FilteredColimits` construction with that restriction removed.

The names are separate from the mathlib owner, and the preservation results are
explicit theorems rather than overlapping global instances.
-/

@[expose] public section


universe v u w

noncomputable section

open CategoryTheory Limits ConcreteCategory

open CategoryTheory.IsFiltered renaming max → max' -- avoid name collision with `_root_.max`.

namespace ModuleCat.UniverseFilteredColimits

section

variable {R : Type w} [Ring R] {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ ModuleCat.{max v u, w} R)

/-- The colimit of `F ⋙ forget₂ (ModuleCat R) AddCommGrpCat` in the category `AddCommGrpCat`.
In the following, we will show that this has the structure of an `R`-module.
-/
def M : AddCommGrpCat :=
  AddCommGrpCat.FilteredColimits.colimit.{v, u}
    (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat.{max v u})

/-- The canonical projection into the colimit, as a quotient type. -/
def M.mk : (Σ j, F.obj j) → M F :=
  fun x ↦ (F ⋙ forget (ModuleCat R)).ιColimitType x.1 x.2

lemma M.mk_surjective (m : M F) :
    ∃ (j : J) (x : F.obj j), M.mk F ⟨j, x⟩ = m :=
  (F ⋙ forget (ModuleCat R)).ιColimitType_jointly_surjective m

theorem M.mk_eq (x y : Σ j, F.obj j)
    (h : ∃ (k : J) (f : x.1 ⟶ k) (g : y.1 ⟶ k), F.map f x.2 = F.map g y.2) : M.mk F x = M.mk F y :=
  Quot.eqvGen_sound (Types.FilteredColimit.eqvGen_colimitTypeRel_of_rel
    (F ⋙ forget (ModuleCat R)) x y h)

lemma M.mk_map {j k : J} (f : j ⟶ k) (x : F.obj j) :
    M.mk F ⟨k, F.map f x⟩ = M.mk F ⟨j, x⟩ :=
  M.mk_eq _ _ _ ⟨k, 𝟙 _, f, by simp⟩

/-- The "unlifted" version of scalar multiplication in the colimit. -/
def colimitSMulAux (r : R) (x : Σ j, F.obj j) : M F :=
  M.mk F ⟨x.1, r • x.2⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem colimitSMulAux_eq_of_rel (r : R) (x y : Σ j, F.obj j)
    (h : Types.FilteredColimit.Rel (F ⋙ forget (ModuleCat R)) x y) :
    colimitSMulAux F r x = colimitSMulAux F r y := by
  apply M.mk_eq
  obtain ⟨k, f, g, hfg⟩ := h
  use k, f, g
  simp only [Functor.comp_obj, Functor.comp_map, ConcreteCategory.hom_ofHom,
    TypeCat.Fun.coe_mk] at hfg
  simp [hfg]

/-- Scalar multiplication in the colimit. See also `colimitSMulAux`. -/
instance colimitHasSMul : SMul R (M F) where
  smul r x := by
    refine Quot.lift (colimitSMulAux F r) ?_ x
    intro x y h
    apply colimitSMulAux_eq_of_rel
    apply Types.FilteredColimit.rel_of_colimitTypeRel
    exact h

lemma colimit_zero_eq (j : J) :
    0 = M.mk F ⟨j, 0⟩ := by
  apply AddMonCat.FilteredColimits.colimit_zero_eq

lemma colimit_add_mk_eq (x y : Σ j, F.obj j) (k : J)
    (f : x.1 ⟶ k) (g : y.1 ⟶ k) :
    M.mk _ x + M.mk _ y = M.mk _ ⟨k, F.map f x.2 + F.map g y.2⟩ := by
  apply AddMonCat.FilteredColimits.colimit_add_mk_eq

lemma colimit_add_mk_eq' {j : J} (x y : F.obj j) :
    M.mk F ⟨j, x⟩ + M.mk F ⟨j, y⟩ = M.mk F ⟨j, x + y⟩ := by
  apply AddMonCat.FilteredColimits.colimit_add_mk_eq'

@[simp]
theorem colimit_smul_mk_eq (r : R) (x : Σ j, F.obj j) : r • M.mk F x = M.mk F ⟨x.1, r • x.2⟩ :=
  rfl

-- Porting note (https://github.com/leanprover-community/mathlib4/issues/11083): writing directly the `Module` instance makes things very slow.
instance colimitMulAction : MulAction R (M F) where
  one_smul x := by
    obtain ⟨j, x, rfl⟩ := M.mk_surjective F x
    simp
  mul_smul r s x := by
    obtain ⟨j, x, rfl⟩ := M.mk_surjective F x
    simp [mul_smul]

instance colimitSMulWithZero : SMulWithZero R (M F) :=
{ colimitMulAction F with
  smul_zero := fun r => by
    rw [colimit_zero_eq _ (IsFiltered.nonempty.some : J), colimit_smul_mk_eq, smul_zero]
  zero_smul := fun x => by
    obtain ⟨j, x, rfl⟩ := M.mk_surjective F x
    simp [← colimit_zero_eq] }

instance colimitModule : Module R (M F) :=
{ colimitMulAction F,
  colimitSMulWithZero F with
  smul_add := fun r x y => by
    obtain ⟨i, x, rfl⟩ := M.mk_surjective F x
    obtain ⟨j, y, rfl⟩ := M.mk_surjective F y
    rw [colimit_smul_mk_eq, colimit_smul_mk_eq,
      colimit_add_mk_eq _ ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
      (IsFiltered.rightToMax i j), colimit_smul_mk_eq, smul_add,
      colimit_add_mk_eq _ ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
      (IsFiltered.rightToMax i j), map_smul, map_smul]
  add_smul r s x := by
    obtain ⟨i, x, rfl⟩ := M.mk_surjective F x
    simp [_root_.add_smul, colimit_add_mk_eq'] }

/-- The bundled `R`-module giving the filtered colimit of a diagram. -/
def colimit : ModuleCat.{max v u, w} R :=
  ModuleCat.of R (M F)

/-- The linear map from a given `R`-module in the diagram to the colimit module. -/
def coconeMorphism (j : J) : F.obj j ⟶ colimit F :=
  ofHom
    { ((AddCommGrpCat.FilteredColimits.colimitCocone
      (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat.{max v u})).ι.app j).hom with
    map_smul' := by solve_by_elim }

/-- The cocone over the proposed colimit module. -/
def colimitCocone : Cocone F where
  pt := colimit F
  ι :=
    { app := coconeMorphism F
      naturality _ _ f := by
        ext
        simpa using! (Types.TypeMax.colimitCocone
          (F ⋙ forget (ModuleCat R))).ι.naturality_apply f _ }

set_option backward.isDefEq.respectTransparency false in
/-- Given a cocone `t` of `F`, the induced monoid linear map from the colimit to the cocone point.
We already know that this is a morphism between additive groups. The only thing left to see is that
it is a linear map, i.e. preserves scalar multiplication.
-/
def colimitDesc (t : Cocone F) : colimit F ⟶ t.pt :=
  let h := (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit (F ⋙ forget₂ _ _))
  let f : colimit F →+ t.pt := (h.desc ((forget₂ _ _).mapCocone t)).hom
  have hf {j : J} (x : F.obj j) : f (M.mk _ ⟨j, x⟩) = t.ι.app j x :=
    congr_hom ((forget AddCommGrpCat).congr_map (h.fac ((forget₂ _ _).mapCocone t) j)) x
  ofHom
    { f with
      map_smul' := fun r x => by
        obtain ⟨j, x, rfl⟩ := M.mk_surjective F x
        simp [hf] }

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma ι_colimitDesc (t : Cocone F) (j : J) :
    dsimp% (colimitCocone F).ι.app j ≫ colimitDesc F t = t.ι.app j :=
  (forget₂ _ AddCommGrpCat).map_injective
    ((AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit (F ⋙ forget₂ _ _)).fac _ _)

/-- The proposed colimit cocone is a colimit in `ModuleCat R`. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc := colimitDesc F
  fac t j := by simp
  uniq t _ h := by
    ext ⟨j, x⟩
    exact (congr_hom ((forget (ModuleCat _)).congr_map (h j)) _).trans
      (congr_hom ((forget (ModuleCat _)).congr_map (ι_colimitDesc F t j)) x).symm

/-- The quotient construction works with an arbitrary coefficient-ring universe.
The module universe contains the index universe; it need not contain the ring universe. -/
theorem preservesColimit_forget₂ :
    PreservesColimit F (forget₂ (ModuleCat.{max v u} R) AddCommGrpCat.{max v u}) :=
  preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F)
    (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
      (F ⋙ forget₂ (ModuleCat.{max v u} R) AddCommGrpCat.{max v u}))

/-- Forgetting to types preserves the explicitly constructed filtered colimit,
independently of the universe of the ring. -/
theorem preservesColimit_forget : PreservesColimit F (forget (ModuleCat.{max v u} R)) := by
  exact preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F)
    (Types.TypeMax.colimitCoconeIsColimit (F ⋙ forget (ModuleCat R)))

end

end ModuleCat.UniverseFilteredColimits

namespace ModuleCat

universe uJ vJ uM uR

open CategoryTheory Limits

/-- Every element of an existing filtered module colimit is represented at a
stage, without a size hypothesis or a preservation hypothesis on `forget`.
The union of the images is a submodule, and the colimit property forces its
inclusion into the cocone point to be an isomorphism. -/
theorem isColimit_exists_module_rep
    {R : Type uR} [Ring R] {J : Type uJ} [Category.{vJ} J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{uM} R) {c : Cocone F} (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : F.obj j), c.ι.app j y = x := by
  let P : Submodule R c.pt :=
    { carrier := {x | ∃ (j : J) (y : F.obj j), c.ι.app j y = x}
      zero_mem' := by
        obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
        exact ⟨j, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨j, y, rfl⟩ ⟨k, z, rfl⟩
        refine ⟨IsFiltered.max j k,
          F.map (IsFiltered.leftToMax j k) y + F.map (IsFiltered.rightToMax j k) z, ?_⟩
        rw [map_add]
        have hy := ConcreteCategory.congr_hom (c.w (IsFiltered.leftToMax j k)) y
        have hz := ConcreteCategory.congr_hom (c.w (IsFiltered.rightToMax j k)) z
        exact congrArg₂ (· + ·) hy hz
      smul_mem' := by
        rintro r _ ⟨j, y, rfl⟩
        exact ⟨j, r • y, map_smul _ _ _⟩ }
  let d : Cocone F :=
    { pt := ModuleCat.of R P
      ι :=
        { app := fun j ↦ ModuleCat.ofHom
            { toFun := fun y ↦ ⟨c.ι.app j y, j, y, rfl⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
          naturality := by
            intro j k f
            ext y
            apply Subtype.ext
            exact ConcreteCategory.congr_hom (c.w f) y } }
  have hd : hc.desc d ≫ ModuleCat.ofHom P.subtype = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hc.fac]
    rfl
  have hx : ((hc.desc d x : P) : c.pt) = x := ConcreteCategory.congr_hom hd x
  rw [← hx]
  exact (hc.desc d x).property

end ModuleCat
