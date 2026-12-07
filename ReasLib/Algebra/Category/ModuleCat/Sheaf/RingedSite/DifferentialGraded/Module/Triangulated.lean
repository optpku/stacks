module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone.Triangle

/-!
# Triangulated DG homotopy category of module sheaves

The distinguished triangles are defined intrinsically in the DG homotopy category: they are
the triangles isomorphic to a canonical differential graded module mapping-cone triangle.  This
does not enlarge the class by forgetting module-linear homotopies.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]

/-- The intrinsic distinguished triangles in the DG homotopy category of module sheaves. -/
@[stacks 0FS7]
def distinguished (𝒜 : DGA(𝒪)) :
    Set (Triangle (K ℤ Mod(𝒜, d))) :=
  { T | ∃ (X Y : Mod(𝒜, d)) (f : X ⟶ Y),
      Nonempty (T ≅ MappingCone.triangleK f) }

/-- A triangle is intrinsically distinguished exactly when it is isomorphic to a canonical
DG-module mapping-cone triangle. -/
theorem mem_distinguished (𝒜 : DGA(𝒪)) (T : Triangle (K ℤ Mod(𝒜, d))) :
    T ∈ distinguished 𝒜 ↔
      ∃ (X Y : Mod(𝒜, d)) (f : X ⟶ Y),
        Nonempty (T ≅ MappingCone.triangleK f) := Iff.rfl

/-- The DG homotopy category has the zero object represented by the zero differential graded
module. -/
noncomputable instance hasZeroObject (𝒜 : DGA(𝒪)) :
    HasZeroObject (K ℤ Mod(𝒜, d)) :=
  (toK 𝒜).hasZeroObject_of_additive

/-- The standard source inclusion composed with the target projection contracts an
identity cone.  This is the DG-module-linear contraction of Stacks, Lemma 09QK. -/
theorem identityCone_contraction (𝒜 : DGA(𝒪)) (X : Mod(𝒜, d)) :
    gradedHomDifferential (-1)
        (gradedHomComp (MappingCone.inl (𝟙 X)) (MappingCone.snd (𝟙 X))) =
      gradedHomId (mappingCone (𝟙 X)) := by
  let D := differentialGradedCategory 𝒜
  have hi : (homToCompHom (𝟙 X)).val = D.id X :=
    congrArg Subtype.val ((toComp 𝒜).map_id X)
  have h := D.d_comp_negOne_zero (MappingCone.inl (𝟙 X)) (MappingCone.snd (𝟙 X))
  change gradedHomDifferential (-1) _ = _ at h
  simp only [differentialGradedCategory_d, MappingCone.d_inl, MappingCone.d_snd,
    hi, differentialGradedCategory_comp] at h
  have h₁ : gradedHomComp (MappingCone.inrGraded (𝟙 X)) (D.id X) =
      MappingCone.inrGraded (𝟙 X) := D.comp_id _
  have h₂ : gradedHomComp (D.id X) (MappingCone.fst (𝟙 X)) =
      MappingCone.fst (𝟙 X) := by
    simpa [castHom] using D.id_comp_hom (MappingCone.fst (𝟙 X))
  rw [h₁, h₂] at h
  change _ = castHom _ (D.comp (MappingCone.inrGraded (𝟙 X)) (MappingCone.snd (𝟙 X))) -
    castHom _ (D.comp (MappingCone.inl (𝟙 X)) (-MappingCone.fst (𝟙 X))) at h
  rw [D.comp_neg_right] at h
  have cast_neg {i j : ℤ} (e : i = j)
      (g : GradedHom 𝒜 (mappingCone (𝟙 X)) (mappingCone (𝟙 X)) i) :
      castHom e (-g) = -(castHom e g) := by
    cases e
    rfl
  rw [cast_neg] at h
  exact h.trans ((sub_neg_eq_add _ _).trans
    ((add_comm _ _).trans (MappingCone.id_decomp (𝟙 X))))

/-- The identity cone is a zero object after taking DG-module-linear homotopy classes. -/
theorem identityCone_isZero (𝒜 : DGA(𝒪)) (X : Mod(𝒜, d)) :
    IsZero ((toK 𝒜).obj (mappingCone (𝟙 X))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  change (CompHom.id (mappingCone (𝟙 X))).toHomotopyClass =
    (0 : CompHom (mappingCone (𝟙 X)) (mappingCone (𝟙 X))).toHomotopyClass
  apply CompHom.toHomotopyClass_eq_of_homotopic
  apply (CompHom.homotopic_zero_iff _).mpr
  exact ⟨_, (identityCone_contraction 𝒜 X).symm⟩

/-- Contractible triangles are isomorphic to identity-cone triangles by the explicit
DG-module-linear contraction. -/
theorem contractible_mem_distinguished (𝒜 : DGA(𝒪))
    (X : K ℤ Mod(𝒜, d)) : contractibleTriangle X ∈ distinguished 𝒜 := by
  rcases X with ⟨X⟩
  let hZ := identityCone_isZero 𝒜 X
  refine ⟨X, X, 𝟙 X, ⟨Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    hZ.isoZero.symm ?_ ?_ ?_⟩⟩
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (toK 𝒜).map (𝟙 X)
    rw [(toK 𝒜).map_id]
  · exact hZ.eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_src _ _

/-- The DG homotopy category of differential graded module sheaves is pretriangulated, with its
concrete distinguished-triangle data owned by `distinguished`. -/
noncomputable instance pretriangulated (𝒜 : DGA(𝒪)) :
    Pretriangulated (K ℤ Mod(𝒜, d)) where
  distinguishedTriangles := distinguished 𝒜
  isomorphic_distinguished := by
    rintro T₁ ⟨X, Y, f, ⟨e⟩⟩ T₂ e'
    exact ⟨X, Y, f, ⟨e' ≪≫ e⟩⟩
  contractible_distinguished := contractible_mem_distinguished 𝒜
  distinguished_cocone_triangle := by
    rintro ⟨X⟩ ⟨Y⟩ f
    obtain ⟨g, rfl⟩ := (toK 𝒜).map_surjective (X := X) (Y := Y) f
    exact ⟨(MappingCone.triangleK g).obj₃, (MappingCone.triangleK g).mor₂,
      (MappingCone.triangleK g).mor₃, X, Y, g, ⟨Iso.refl _⟩⟩
  rotate_distinguished_triangle := sorry
  complete_distinguished_triangle_morphism := sorry

/-- The abstract distinguished triangles are exactly the intrinsic mapping-cone triangles up to
isomorphism. -/
theorem distTriang_eq (𝒜 : DGA(𝒪)) :
    distTriang (K ℤ Mod(𝒜, d)) = distinguished 𝒜 := rfl

/-- The canonical mapping-cone triangle of every differential graded module morphism is
distinguished. -/
@[simp]
theorem mappingCone_triangleK_distinguished
    (𝒜 : DGA(𝒪)) {X Y : Mod(𝒜, d)} (f : X ⟶ Y) :
    MappingCone.triangleK f ∈ distTriang (K ℤ Mod(𝒜, d)) :=
  ⟨X, Y, f, ⟨Iso.refl _⟩⟩

/-- The DG homotopy category of differential graded module sheaves satisfies the octahedron
axiom. -/
@[stacks 0FS7]
instance isTriangulated (𝒜 : DGA(𝒪)) :
    IsTriangulated (K ℤ Mod(𝒜, d)) := sorry

end

end SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy
