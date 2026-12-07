module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.CategoryTheory.Sites.Sheafification

open CategoryTheory AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

/-- A morphism of set-valued sheaves on the small étale site is a monomorphism
if and only if its map on every geometric stalk is injective. -/
theorem sheafTypeMap_mono_iff_stalk {F G : Sheaf (smallEtaleTopology S) (Type u)}
    (a : F ⟶ G) :
    Mono a ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Function.Injective
        (ConcreteCategory.hom ((Scheme.pointSmallEtale s).sheafFiber.map a)) := sorry

/-- A morphism of set-valued sheaves on the small étale site is an epimorphism
if and only if its map on every geometric stalk is surjective. -/
theorem sheafTypeMap_epi_iff_stalk {F G : Sheaf (smallEtaleTopology S) (Type u)}
    (a : F ⟶ G) :
    Epi a ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Function.Surjective
        (ConcreteCategory.hom ((Scheme.pointSmallEtale s).sheafFiber.map a)) := sorry

/-- A short complex of abelian sheaves on the small étale site is exact
if and only if its image on every geometric stalk is exact. -/
theorem sheafAbelian_exact_iff_stalk
    (C : ShortComplex (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})) :
    C.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (((Scheme.pointSmallEtale s).sheafFiber : _ ⥤ AddCommGrpCat.{u}).mapShortComplex.obj C).Exact := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Geometric stalks detect isomorphisms of abelian étale sheaves. The conservative
family is supplied by mathlib's étale points, using algebraic closures of residue
fields; forgetting abelian groups preserves sheaves because it is corepresentable. -/
theorem sheafAbelian_isIso_of_geometricStalk
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G)
    (h : ∀ s : GeometricPoint S, IsIso (s.toSmallEtalePoint.sheafFiber.map a)) :
    IsIso a := by
  have hP : (ObjectProperty.ofObj (fun s : GeometricPoint S ↦
      s.toSmallEtalePoint)).IsConservativeFamilyOfPoints := by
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
  rw [(hP.jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨_, ⟨s⟩⟩
  exact h s

end AlgebraicGeometry.Scheme.Etale
