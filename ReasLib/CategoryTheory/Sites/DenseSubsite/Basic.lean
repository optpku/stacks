module

public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Sheafification units on a subsite

Continuous and cocontinuous restriction commutes with sheafification. Consequently,
if the restriction of a presheaf is already a sheaf, the restricted *specified*
sheafification unit is invertible. No choice of an unrelated comparison is involved.
-/

@[expose] public section

namespace CategoryTheory.Functor

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [G.IsCocontinuous J K]
    [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]
    [HasWeakSheafify J A] [HasWeakSheafify K A]

/-- Restricting the specified sheafification unit gives an isomorphism whenever
the restricted presheaf is a sheaf. Cover density and fullness are not needed. -/
theorem isIso_whiskerLeft_toSheafify_of_isSheaf (P : Dᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf J (G.op ⋙ P)) :
    IsIso (whiskerLeft G.op (toSheafify K P)) := by
  let e := G.pushforwardContinuousSheafificationCompatibility A J K
  have he : IsIso ((e.hom.app P).hom) :=
    inferInstanceAs (IsIso ((sheafToPresheaf J A).map (e.hom.app P)))
  rw [← G.toSheafify_pullbackSheafificationCompatibility A J K P]
  change IsIso (toSheafify J (G.op ⋙ P) ≫ (e.hom.app P).hom)
  exact IsIso.comp_isIso' (isIso_toSheafify J hP) he

/-- The same result at each object of the subsite, for the actual unit component. -/
theorem isIso_toSheafify_app_of_restriction_isSheaf (P : Dᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf J (G.op ⋙ P)) (U : Cᵒᵖ) :
    IsIso ((toSheafify K P).app (G.op.obj U)) := by
  letI := G.isIso_whiskerLeft_toSheafify_of_isSheaf J K P hP
  exact inferInstanceAs (IsIso ((whiskerLeft G.op (toSheafify K P)).app U))

end CategoryTheory.Functor
