module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u v

variable {S : Scheme.{u}}

namespace AlgebraicGeometry.Scheme.GeometricPoint

/-- A geometric point of a scheme determines the canonical point of its small étale site. -/
noncomputable def toSmallEtalePoint (s : GeometricPoint S) :
    (smallEtaleTopology S).Point :=
  @Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom

set_option backward.isDefEq.respectTransparency false in
/-- Geometric points form a conservative family on the small étale site.
This is mathlib's étale enough-points theorem, with the covering family
provided by algebraic closures of the residue fields. -/
theorem isConservativeFamily_toSmallEtalePoint (S : Scheme.{u}) :
    (ObjectProperty.ofObj (fun s : GeometricPoint S ↦ s.toSmallEtalePoint)).IsConservativeFamilyOfPoints := by
  letI : ∀ s : GeometricPoint S, Field s.K := fun s ↦ s.field
  letI : ∀ s : GeometricPoint S, IsSepClosed s.K := fun s ↦
    @IsSepClosed.of_isAlgClosed s.K s.field s.isAlgClosed
  apply Scheme.isConservative_pointSmallEtale (fun s : GeometricPoint S ↦ s.hom)
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let Ω := AlgebraicClosure (S.residueField x)
  let f := (Scheme.SpecToEquivOfField Ω S).symm
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) Ω)⟩
  refine ⟨GeometricPoint.of Ω f, default, ?_⟩
  change f default = x
  simp [f]

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.Etale

/-- The stalk of a presheaf on the small étale site at a geometric point is the
presheaf fiber of the associated small-étale point, namely the colimit over
pointed étale neighborhoods. The coefficient universe may be larger than the
scheme universe; in particular this includes `Type (u + 1)`. -/
noncomputable abbrev stalk (s : Scheme.GeometricPoint S)
    (F : S.Etaleᵒᵖ ⥤ Type (max u v)) : Type (max u v) :=
  (@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber.obj F

/-- The presheaf fiber of the canonical small-étale point at a geometric point is its geometric
étale stalk. -/
theorem pointSmallEtale_stalk (s : Scheme.GeometricPoint S)
    (F : S.Etaleᵒᵖ ⥤ Type (max u v)) :
    (@Scheme.pointSmallEtale S s.K inferInstance
      (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber.obj F =
      Scheme.Etale.stalk s F := rfl

end AlgebraicGeometry.Scheme.Etale
