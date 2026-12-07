module

public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone.Comparison

/-!
# Canonical geometry for a closed immersion at infinity

This is the scheme-facing geometry used by virtual-normal-bundle constructions.  The
deformation space and its infinity fibre are the explicit Rees construction from
`Blowup.AtInfinity`; the cone and bundle maps are the canonical relative-spectrum maps.
No model, isomorphism, or inverse is selected from an existence proposition.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}}

/-- The canonical cone-to-normal-bundle embedding for the affine-glued models. -/
noncomputable def normalConeEmbedding (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalCone i ⟶ canonicalNormalBundle i :=
  canonicalNormalConeToNormalBundle i

/-- The canonical cone embedding is the relative-spectrum map induced by `symmetricToTotal`. -/
theorem normalConeEmbedding_eq (i : Z ⟶ X) [IsImmersion i] :
    normalConeEmbedding i =
      normalConeToNormalBundle i (canonicalNormalConeModel i)
        (canonicalNormalBundleModel i) :=
  canonicalNormalConeToNormalBundle_eq i

/-- The canonical normal-cone embedding is a closed immersion. -/
theorem normalConeEmbedding_isClosedImmersion (i : Z ⟶ X) [IsImmersion i] :
    IsClosedImmersion (normalConeEmbedding i) := by
  rw [normalConeEmbedding, canonicalNormalConeToNormalBundle_eq]
  exact normalConeToNormalBundle_isClosedImmersion i
    (canonicalNormalConeModel i) (canonicalNormalBundleModel i)

instance normalConeEmbedding_isClosedImmersion_inst (i : Z ⟶ X) [IsImmersion i] :
    IsClosedImmersion (normalConeEmbedding i) :=
  normalConeEmbedding_isClosedImmersion i

/-- The normal-cone embedding is over the centre of the immersion. -/
theorem normalConeEmbedding_over (i : Z ⟶ X) [IsImmersion i] :
    normalConeEmbedding i ≫ normalBundleπ i (canonicalNormalBundleModel i) =
      canonicalNormalConeπ i :=
  by
    rw [normalConeEmbedding]
    exact canonicalNormalConeToNormalBundle_over i

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

variable {S X Z : Scheme.{u}}

/-- The explicit Rees deformation space of the parameter graph of `i` over `S`. -/
noncomputable def parameterDeformationSpace (p : X ⟶ S) (i : Z ⟶ X) : Scheme.{u} :=
  Blowup.AtInfinity.space (Over.mk p) i

/-- The structural morphism of the explicit parameter deformation space. -/
noncomputable def parameterDeformationMap (p : X ⟶ S) (i : Z ⟶ X) :
    parameterDeformationSpace p i ⟶ ProjectiveLineFamily.space (Over.mk p) :=
  Blowup.AtInfinity.π (Over.mk p) i

theorem parameterDeformationMap_isBlowup (p : X ⟶ S) (i : Z ⟶ X) :
    IsBlowup (parameterDeformationMap p i)
      ((i ≫ ProjectiveLineFamily.infinitySection (Over.mk p)).ker) :=
  Blowup.AtInfinity.isBlowup (Over.mk p) i

/-- The special fibre at infinity, formed by the actual pullback of the Rees map. -/
noncomputable def parameterInfinityFiber (p : X ⟶ S) (i : Z ⟶ X) : Scheme.{u} :=
  Blowup.AtInfinity.infinityFiber (Over.mk p) i

theorem parameterInfinityFiber_eq_pullback (p : X ⟶ S) (i : Z ⟶ X) :
    parameterInfinityFiber p i =
      pullback (parameterDeformationMap p i)
        (ProjectiveLineFamily.infinitySection (Over.mk p)) := rfl

/-- The inclusion of the parameter special fibre into the deformation space. -/
noncomputable def parameterInfinityInclusion (p : X ⟶ S) (i : Z ⟶ X) :
    parameterInfinityFiber p i ⟶ parameterDeformationSpace p i :=
  Blowup.AtInfinity.infinityInclusion (Over.mk p) i

/-- The projection of the parameter special fibre to the ambient scheme. -/
noncomputable def parameterInfinityToX (p : X ⟶ S) (i : Z ⟶ X) :
    parameterInfinityFiber p i ⟶ X :=
  Blowup.AtInfinity.infinityToX (Over.mk p) i

@[reassoc]
theorem parameterInfinityInclusion_map (p : X ⟶ S) (i : Z ⟶ X) :
    parameterInfinityInclusion p i ≫ parameterDeformationMap p i =
      parameterInfinityToX p i ≫ ProjectiveLineFamily.infinitySection (Over.mk p) :=
  Blowup.AtInfinity.infinityInclusion_π (Over.mk p) i

instance parameterInfinityInclusion_isClosedImmersion (p : X ⟶ S) (i : Z ⟶ X) :
    IsClosedImmersion (parameterInfinityInclusion p i) := by
  exact Blowup.AtInfinity.infinityInclusion_isClosedImmersion (Over.mk p) i

/-- The canonical normal-cone map into the parameter infinity fibre. -/
noncomputable def parameterNormalConeEmbedding (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    @Scheme.canonicalNormalCone _ _ i (IsImmersion.instOfIsClosedImmersion i) ⟶
      parameterInfinityFiber p i := by
  change @Scheme.canonicalNormalCone _ _ i (IsImmersion.instOfIsClosedImmersion i) ⟶
    Blowup.AtInfinity.infinityFiber (Over.mk p) i
  exact @Blowup.AtInfinity.normalConeToInfinity S (Over.mk p) Z i h_i

/-- The parameter-fibre cone map is an open immersion. -/
theorem parameterNormalConeEmbedding_isOpenImmersion (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    IsOpenImmersion (parameterNormalConeEmbedding p i) := by
  change IsOpenImmersion
    (@Blowup.AtInfinity.normalConeToInfinity S (Over.mk p) Z i h_i)
  exact @Blowup.AtInfinity.normalConeToInfinity_isOpenImmersion S (Over.mk p) Z i h_i

/-- The parameter-fibre cone map is compatible with projection to `X`. -/
@[reassoc]
theorem parameterNormalConeEmbedding_toX (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    parameterNormalConeEmbedding p i ≫ parameterInfinityToX p i =
      Scheme.canonicalNormalConeπ i ≫ i := by
  change @Blowup.AtInfinity.normalConeToInfinity S (Over.mk p) Z i h_i ≫
      Blowup.AtInfinity.infinityToX (Over.mk p) i = Scheme.canonicalNormalConeπ i ≫ i
  exact @Blowup.AtInfinity.normalConeToInfinity_toX S (Over.mk p) Z i h_i

/-- The same cone map viewed in the canonical Gysin-at-infinity fibre. -/
noncomputable def parameterNormalConeToGysinInfinity (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    @Scheme.canonicalNormalCone _ _ i (IsImmersion.instOfIsClosedImmersion i) ⟶
      (BivariantClass.GysinAtInfinity.infinityFiber
        (Over.mk p) (parameterDeformationMap p i)).left := by
  change @Scheme.canonicalNormalCone _ _ i (IsImmersion.instOfIsClosedImmersion i) ⟶
    (BivariantClass.GysinAtInfinity.infinityFiber
      (Over.mk p) (Blowup.AtInfinity.π (Over.mk p) i)).left
  exact @BivariantClass.GysinAtInfinity.normalConeToReesInfinity S (Over.mk p) Z i h_i

theorem parameterNormalConeToGysinInfinity_isOpenImmersion (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    IsOpenImmersion (parameterNormalConeToGysinInfinity p i) := by
  change IsOpenImmersion
    (@BivariantClass.GysinAtInfinity.normalConeToReesInfinity S (Over.mk p) Z i h_i)
  exact @BivariantClass.GysinAtInfinity.normalConeToReesInfinity_isOpenImmersion
    S (Over.mk p) Z i h_i

@[reassoc]
theorem parameterNormalConeToGysinInfinity_inclusion (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    parameterNormalConeToGysinInfinity p i ≫
        (BivariantClass.GysinAtInfinity.infinityInclusion
          (Over.mk p) (parameterDeformationMap p i)).left =
      @Blowup.AtInfinity.normalConeToSpace S (Over.mk p) Z i h_i := by
  change @BivariantClass.GysinAtInfinity.normalConeToReesInfinity S (Over.mk p) Z i h_i ≫
      (BivariantClass.GysinAtInfinity.infinityInclusion
        (Over.mk p) (Blowup.AtInfinity.π (Over.mk p) i)).left =
      @Blowup.AtInfinity.normalConeToSpace S (Over.mk p) Z i h_i
  exact @BivariantClass.GysinAtInfinity.normalConeToReesInfinity_inclusion
    S (Over.mk p) Z i h_i

@[reassoc]
theorem parameterNormalConeToGysinInfinity_toX (p : X ⟶ S) (i : Z ⟶ X)
    [h_i : IsClosedImmersion i] :
    parameterNormalConeToGysinInfinity p i ≫
        (BivariantClass.GysinAtInfinity.infinityToX
          (Over.mk p) (parameterDeformationMap p i)).left =
      Scheme.canonicalNormalConeπ i ≫ i := by
  change @BivariantClass.GysinAtInfinity.normalConeToReesInfinity S (Over.mk p) Z i h_i ≫
      (BivariantClass.GysinAtInfinity.infinityToX
        (Over.mk p) (Blowup.AtInfinity.π (Over.mk p) i)).left =
      Scheme.canonicalNormalConeπ i ≫ i
  exact @BivariantClass.GysinAtInfinity.normalConeToReesInfinity_toX S (Over.mk p) Z i h_i

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end
