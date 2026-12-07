module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Shift

/-!
# Mapping-cone triangles of differential graded module sheaves

This leaf supplies the canonical maps into and out of a differential graded mapping cone,
assembles the corresponding triangles before and after passage to the DG homotopy category,
and compares the underlying triangle with Mathlib's cochain-complex mapping-cone triangle.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule.MappingCone

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]
variable {𝒜 : DGA(𝒪)} {K L : Mod(𝒜, d)}

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inclusion of the target into the mapping cone. -/
noncomputable def inr (f : K ⟶ L) :
    L ⟶ _root_.SheafOfModules.RingedSite.DifferentialGradedModule.mappingCone f where
  toCochainMap :=
    { f := fun _ ↦ biprod.inl
      comm' := by
        intro i j hij
        have hj : i + 1 = j := hij
        subst j
        rw [mappingCone_d_desc_lift]
        exact biprod.inl_desc _ _ }
  comm := by
    intro n m
    change L.smul n m ≫ biprod.inl =
      (tensorRight (𝒜.toComplex.X m)).map biprod.inl ≫ mappingConeSmul n m
    dsimp only [mappingConeSmul, mappingConeTerm]
    apply biprod.hom_ext <;>
      simp only [mappingConeSmul, Category.assoc, biprod.map_fst, biprod.map_snd,
        Functor.mapBiprod_hom, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← Functor.map_comp_assoc, biprod.inl_fst, biprod.inl_snd,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, Functor.map_id,
        Functor.map_zero, Category.id_comp, Category.comp_id, comp_zero, zero_comp]
    exact ((congrArg (fun g ↦ g ≫ L.smul n m)
      ((tensorRight (𝒜.toComplex.X m)).map_id (L.toComplex.X n))).trans
        (Category.id_comp _)).symm

/-- The mapping-cone inclusion is the first biproduct inclusion in every degree. -/
@[simp]
theorem inr_f (f : K ⟶ L) (n : ℤ) :
    (inr f).toCochainMap.f n =
      (biprod.inl : L.toComplex.X n ⟶
        L.toComplex.X n ⊞ K.toComplex.X (n + 1)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism from the mapping cone to the shift of its source. -/
noncomputable def toShift (f : K ⟶ L) :
    _root_.SheafOfModules.RingedSite.DifferentialGradedModule.mappingCone f ⟶
      Shift.obj K 1 where
  toCochainMap :=
    { f := fun _ ↦ -biprod.snd
      comm' := by
        intro i j hij
        have hj : i + 1 = j := hij
        subst j
        rw [mappingCone_d_desc_lift, Shift.obj_d]
        change
          (-biprod.snd : L.toComplex.X i ⊞ K.toComplex.X (i + 1) ⟶
            K.toComplex.X (i + 1)) ≫
              ((1 : ℤ).negOnePow • K.toComplex.d (i + 1) (i + 1 + 1)) =
            biprod.desc (L.toComplex.d i (i + 1) ≫ biprod.inl)
                (biprod.lift (f.toCochainMap.f (i + 1))
                  (-K.toComplex.d (i + 1) (i + 1 + 1))) ≫
              (-biprod.snd : L.toComplex.X (i + 1) ⊞ K.toComplex.X (i + 1 + 1) ⟶
                K.toComplex.X (i + 1 + 1))
        apply biprod.hom_ext' <;>
          simp [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
            biprod.lift_snd, biprod.inl_snd, biprod.inr_snd,
            biprod.inl_snd_assoc, biprod.inr_snd_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp] }
  comm := by
    intro n m
    change mappingConeSmul n m ≫ (-biprod.snd) =
      (tensorRight (𝒜.toComplex.X m)).map (-biprod.snd) ≫ _
    rw [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg ((fst f).comm n m)

/-- The map from the mapping cone to the shifted source is minus the second biproduct
projection in every degree. -/
@[simp]
theorem toShift_f (f : K ⟶ L) (n : ℤ) :
    (toShift f).toCochainMap.f n =
      -(biprod.snd :
        L.toComplex.X n ⊞ K.toComplex.X (n + 1) ⟶ K.toComplex.X (n + 1)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cone inclusion followed by the projection to the shifted source is zero. -/
@[reassoc]
theorem inr_toShift (f : K ⟶ L) :
    inr f ≫ toShift f = 0 := by
  apply hom_ext
  intro n
  change biprod.inl ≫ (-biprod.snd) = 0
  simp only [Preadditive.comp_neg, biprod.inl_snd, neg_zero]

/-- The mapping-cone triangle in the category of differential graded modules. -/
noncomputable def triangle (f : K ⟶ L) : Triangle Mod(𝒜, d) :=
  Triangle.mk f (inr f) (toShift f)

/-- The first object of the module-level mapping-cone triangle is the source. -/
@[simp]
theorem triangle_obj₁ (f : K ⟶ L) :
    (triangle f).obj₁ = K := by
  rfl

/-- The second object of the module-level mapping-cone triangle is the target. -/
@[simp]
theorem triangle_obj₂ (f : K ⟶ L) :
    (triangle f).obj₂ = L := by
  rfl

/-- The third object of the module-level mapping-cone triangle is the mapping cone. -/
@[simp]
theorem triangle_obj₃ (f : K ⟶ L) :
    (triangle f).obj₃ =
      _root_.SheafOfModules.RingedSite.DifferentialGradedModule.mappingCone f := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying cochain-complex triangle is canonically isomorphic to Mathlib's standard
mapping-cone triangle. -/
noncomputable def underlyingTriangleIso (f : K ⟶ L) :
    (forgetToComplex 𝒜).mapTriangle.obj (triangle f) ≅
      CochainComplex.mappingCone.triangle f.toCochainMap :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (_root_.SheafOfModules.RingedSite.DifferentialGradedModule.mappingConeToCochainMappingCone f)
    (by
      change f.toCochainMap ≫ 𝟙 _ = 𝟙 _ ≫ f.toCochainMap
      simp)
    (by
      apply HomologicalComplex.hom_ext
      intro n
      change biprod.inl ≫ (cochainMappingConeXIso f n).inv =
        𝟙 _ ≫ (CochainComplex.mappingCone.inr f.toCochainMap).f n
      simp [cochainMappingConeXIso, ← biprod.braiding'_eq_braiding,
        biprod.braiding'_inv, Category.assoc, CochainComplex.mappingCone.inr,
        biprod.inl_desc_assoc, HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv])
    (by
      simp only [Functor.mapTriangle, triangle, Triangle.mk_mor₃,
        Iso.refl_hom, Functor.map_id, Category.comp_id]
      change (toShift f).toCochainMap ≫ 𝟙 _ =
        (mappingConeToCochainMappingCone f).hom ≫
          (CochainComplex.mappingCone.triangle f.toCochainMap).mor₃
      rw [Category.comp_id]
      apply HomologicalComplex.hom_ext
      intro n
      change -biprod.snd = (cochainMappingConeXIso f n).inv ≫
        (CochainComplex.mappingCone.triangle f.toCochainMap).mor₃.f n
      apply biprod.hom_ext'
      · simp only [cochainMappingConeXIso, Iso.trans_inv,
          ← biprod.braiding'_eq_braiding, biprod.braiding'_inv,
          Category.assoc, biprod.inl_desc_assoc,
          HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv_assoc,
          Preadditive.comp_neg, biprod.inl_snd, neg_zero]
        exact (CochainComplex.mappingCone.inr_f_triangle_mor₃_f f.toCochainMap n).symm
      · simp only [cochainMappingConeXIso, Iso.trans_inv,
          ← biprod.braiding'_eq_braiding, biprod.braiding'_inv,
          Category.assoc, biprod.inr_desc_assoc,
          HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv_assoc,
          Preadditive.comp_neg, biprod.inr_snd]
        have h := CochainComplex.mappingCone.inl_v_triangle_mor₃_f
          f.toCochainMap (n + 1) n (by omega)
        simp only [CochainComplex.shiftFunctorObjXIso,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv] at h
        change
          (HomologicalComplex.homotopyCofiber.inlX f.toCochainMap (n + 1) n rfl ≫
            (CochainComplex.mappingCone.triangle f.toCochainMap).mor₃.f n :
              K.toComplex.X (n + 1) ⟶ K.toComplex.X (n + 1)) = -(𝟙 _) at h
        exact h.symm)

/-- The mapping-cone triangle in the DG homotopy category. -/
noncomputable def triangleK (f : K ⟶ L) :
    Triangle (DifferentialGradedCategory.K ℤ Mod(𝒜, d)) :=
  (toK 𝒜).mapTriangle.obj (triangle f)

/-- The first object of the homotopy-category mapping-cone triangle is represented by the
source module. -/
@[simp]
theorem triangleK_obj₁ (f : K ⟶ L) :
    (triangleK f).obj₁ = ⟨K⟩ := by
  rfl

/-- The second object of the homotopy-category mapping-cone triangle is represented by the
target module. -/
@[simp]
theorem triangleK_obj₂ (f : K ⟶ L) :
    (triangleK f).obj₂ = ⟨L⟩ := by
  rfl

/-- The third object of the homotopy-category mapping-cone triangle is represented by the
mapping cone. -/
@[simp]
theorem triangleK_obj₃ (f : K ⟶ L) :
    (triangleK f).obj₃ =
      ⟨_root_.SheafOfModules.RingedSite.DifferentialGradedModule.mappingCone f⟩ := by
  rfl

/-- The first morphism of the homotopy-category mapping-cone triangle is the image of `f`. -/
@[simp]
theorem triangleK_mor₁ (f : K ⟶ L) :
    (triangleK f).mor₁ = (toK 𝒜).map f := by
  rfl

/-- The second morphism of the homotopy-category mapping-cone triangle is the image of the
canonical cone inclusion. -/
@[simp]
theorem triangleK_mor₂ (f : K ⟶ L) :
    (triangleK f).mor₂ = (toK 𝒜).map (inr f) := by
  rfl

/-- The third morphism of the homotopy-category mapping-cone triangle is the cone projection
followed by the shift comparison for `toK`. -/
@[simp]
theorem triangleK_mor₃ (f : K ⟶ L) :
    (triangleK f).mor₃ =
      (toK 𝒜).map (toShift f) ≫
        ((toK 𝒜).commShiftIso (1 : ℤ)).hom.app K := by
  rfl

end

end SheafOfModules.RingedSite.DifferentialGradedModule.MappingCone
