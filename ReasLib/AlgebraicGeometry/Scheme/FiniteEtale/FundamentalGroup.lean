module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]

/-- Two geometric points of a connected scheme have isomorphic finite étale fiber functors. -/
theorem existsIso_finiteFiber (xbar xbar' : GeometricPoint X) :
    Nonempty (finiteFiber xbar ≅ finiteFiber xbar') := sorry

/-- Conjugation by a fiber isomorphism is continuous for the canonical automorphism topologies. -/
theorem continuous_conjAut {xbar xbar' : GeometricPoint X}
    (t : finiteFiber xbar ≅ finiteFiber xbar') : Continuous t.conjAut := by
  rw [Topology.IsInducing.continuous_iff
    (autEmbedding_isClosedEmbedding _).isInducing, continuous_pi_iff]
  intro V
  change Continuous fun a : Aut (finiteFiber xbar) ↦
    (t.app V).conjAut (autEmbedding (finiteFiber xbar) a V)
  exact continuous_of_discreteTopology.comp
    ((continuous_apply _).comp continuous_induced_dom)

/-- A fiber isomorphism induces a continuous isomorphism of geometric fundamental groups. -/
noncomputable def autEquiv {xbar xbar' : GeometricPoint X}
    (t : finiteFiber xbar ≅ finiteFiber xbar') :
    Aut (finiteFiber xbar) ≃ₜ* Aut (finiteFiber xbar') where
  toMulEquiv := t.conjAut
  continuous_toFun := continuous_conjAut t
  continuous_invFun := continuous_conjAut t.symm

/-- The continuous homomorphism underlying a change of geometric base point. -/
noncomputable def autHom {xbar xbar' : GeometricPoint X}
    (t : finiteFiber xbar ≅ finiteFiber xbar') :
    Aut (finiteFiber xbar) →ₜ* Aut (finiteFiber xbar') :=
  ContinuousMonoidHom.toContinuousMonoidHom (autEquiv t)

/-- Changing the fiber isomorphism changes the fundamental-group isomorphism by inner conjugation. -/
theorem autEquiv_conj {xbar xbar' : GeometricPoint X}
    (t t' : finiteFiber xbar ≅ finiteFiber xbar') :
    ∃ g : Aut (finiteFiber xbar'), ∀ σ : Aut (finiteFiber xbar),
      autEquiv t' σ = g * autEquiv t σ * g⁻¹ := sorry

/-- Change of geometric base point is compatible with the finite continuous action functors. -/
theorem autEquiv_catCommSq {xbar xbar' : GeometricPoint X}
    (t : finiteFiber xbar ≅ finiteFiber xbar') :
    Nonempty (CatCommSq (𝟭 (Scheme.FiniteEtale X)) (fiberAction xbar') (fiberAction xbar)
      (ContAction.res FintypeCat (autHom t))) := sorry

/-- A morphism of connected schemes induces the canonical continuous fundamental-group homomorphism. -/
noncomputable def fundamentalGroupMap (f : X ⟶ Y) (xbar : GeometricPoint X) :
    Aut (finiteFiber xbar) →ₜ* Aut (finiteFiber (map xbar f)) :=
  inducedContinuousHomCore (finiteFiber (map xbar f)) (finiteFiber xbar)
    (Scheme.finiteEtaleBaseChange f) (finiteFiberBaseChangeIso f xbar)

/-- The map on automorphism groups obtained from the geometric (``direct'')
fiber presentation. -/
noncomputable abbrev directMap (f : X ⟶ Y) (xbar : GeometricPoint X) :
    Aut (finiteFiber xbar) →ₜ* Aut (finiteFiber (map xbar f)) :=
  fundamentalGroupMap f xbar

/- The postcomposition operation on geometric points is functorial.  These
equalities are exposed here so the direct map laws can use explicit canonical
casts when the iterated target point is only propositionally equal to the
target of the composite. -/
omit [ConnectedSpace X] in
@[simp]
theorem map_id (xbar : GeometricPoint X) :
    map xbar (𝟙 X) = xbar := by
  cases xbar
  rfl

omit [ConnectedSpace X] [ConnectedSpace Y] in
@[simp]
theorem map_comp {Z : Scheme.{u}} (xbar : GeometricPoint X)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    map xbar (f ≫ g) = map (map xbar f) g := by
  cases xbar
  rfl

/- Canonical casts for the two functoriality equalities above.  Since they are
built with `eqToIso`, their data is determined by the displayed equalities. -/
noncomputable def finiteFiberMapIdIso (xbar : GeometricPoint X) :
    finiteFiber (map xbar (𝟙 X)) ≅ finiteFiber xbar :=
  eqToIso (congrArg finiteFiber (map_id xbar))

noncomputable def finiteFiberMapCompIso {Z : Scheme.{u}}
    (xbar : GeometricPoint X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    finiteFiber (map (map xbar f) g) ≅ finiteFiber (map xbar (f ≫ g)) :=
  eqToIso (congrArg finiteFiber (map_comp xbar f g).symm)

/-- The canonical identification of the geometric-point and lift presentations.
It is an identity isomorphism because both facades are defined from the same
finite étale lift functor. -/
noncomputable def finiteFiberLiftIso (xbar : GeometricPoint X) :
    finiteFiber xbar ≅ Scheme.finiteEtaleLiftFiber xbar.hom :=
  Iso.refl _

/-- The two implementations use this same lift comparison.  The equality is
recorded as a named proposition so downstream square proofs can use it without
unfolding either route. -/
theorem directMap_eq_packedMap (f : X ⟶ Y) (xbar : GeometricPoint X)
    [IsSepClosed xbar.K] :
    directMap f xbar = Scheme.Hom.packedMap f xbar.hom := by
  rfl

/-- The topological automorphism-group equivalence induced by the canonical
fiber identification. -/
noncomputable def finiteFiberLiftAutEquiv (xbar : GeometricPoint X) :
    Aut (finiteFiber xbar) ≃ₜ* Aut (Scheme.finiteEtaleLiftFiber xbar.hom) where
  toMulEquiv := (finiteFiberLiftIso xbar).conjAut
  continuous_toFun := continuous_conjAut (finiteFiberLiftIso xbar)
  continuous_invFun := continuous_conjAut (finiteFiberLiftIso xbar).symm

/-- The specified fiber comparison preserves each automorphism on actual lifts. -/
@[simp]
theorem finiteFiberLiftAutEquiv_apply (xbar : GeometricPoint X)
    (a : Aut (finiteFiber xbar)) : finiteFiberLiftAutEquiv xbar a = a := by
  apply Iso.ext
  change 𝟙 (finiteFiber xbar) ≫ a.hom ≫ 𝟙 (finiteFiber xbar) = a.hom
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The two fundamental-group maps commute with the specified topological
automorphism-group comparisons at source and target. -/
theorem directMap_packedMap_commutes (f : X ⟶ Y) (xbar : GeometricPoint X)
    [IsSepClosed xbar.K] (a : Aut (finiteFiber xbar)) :
    finiteFiberLiftAutEquiv (map xbar f) (directMap f xbar a) =
      Scheme.Hom.packedMap f xbar.hom (finiteFiberLiftAutEquiv xbar a) := by
  calc
    _ = directMap f xbar a := finiteFiberLiftAutEquiv_apply _ _
    _ = Scheme.Hom.packedMap f xbar.hom a :=
      congrArg (fun h ↦ h a) (directMap_eq_packedMap f xbar)
    _ = _ := congrArg (fun z ↦ Scheme.Hom.packedMap f xbar.hom z)
      (finiteFiberLiftAutEquiv_apply xbar a).symm

/-- The bridge is an equality of continuous group homomorphisms, with both
vertical arrows induced by the fixed fiber identification. -/
theorem directMap_packedMap_square (f : X ⟶ Y) (xbar : GeometricPoint X)
    [IsSepClosed xbar.K] :
    (ContinuousMonoidHom.toContinuousMonoidHom
        (finiteFiberLiftAutEquiv (map xbar f))).comp (directMap f xbar) =
      (Scheme.Hom.packedMap f xbar.hom).comp
        (ContinuousMonoidHom.toContinuousMonoidHom (finiteFiberLiftAutEquiv xbar)) := by
  apply ContinuousMonoidHom.ext
  exact directMap_packedMap_commutes f xbar

/-- The geometric-point route preserves the identity scheme morphism after
the canonical base-point identification. -/
theorem directMap_id (xbar : GeometricPoint X) [IsSepClosed xbar.K]
    (a : Aut (finiteFiber xbar)) :
    (directMap (𝟙 X) xbar a).hom ≫
        (Scheme.finiteEtaleFiberAtCongr (Category.comp_id xbar.hom)).hom =
      (Scheme.finiteEtaleFiberAtCongr (Category.comp_id xbar.hom)).hom ≫ a.hom := by
  exact Scheme.Hom.fundamentalGroupMap_id xbar.hom a

/-- The geometric-point route preserves composition, with the same canonical
base-point reassociation as the lift route. -/
theorem directMap_comp {Z : Scheme.{u}} [ConnectedSpace Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) (xbar : GeometricPoint X) [IsSepClosed xbar.K]
    (a : Aut (finiteFiber xbar)) :
    (directMap g (map xbar f) (directMap f xbar a)).hom ≫
        (Scheme.finiteEtaleFiberAtCongr (Category.assoc xbar.hom f g)).hom =
      (Scheme.finiteEtaleFiberAtCongr (Category.assoc xbar.hom f g)).hom ≫
        (directMap (f ≫ g) xbar a).hom := by
  exact Scheme.Hom.fundamentalGroupMap_comp f g xbar.hom a

omit [ConnectedSpace X] in
/-- The identity cast agrees with the specified transport of the underlying
field-valued point. -/
theorem finiteFiberMapIdIso_eq (xbar : GeometricPoint X) [IsSepClosed xbar.K] :
    finiteFiberMapIdIso xbar =
      Scheme.finiteEtaleFiberAtCongr (Category.comp_id xbar.hom) := rfl

omit [ConnectedSpace X] [ConnectedSpace Y] in
/-- The composition cast agrees with the specified reassociation of the
underlying field-valued point. -/
theorem finiteFiberMapCompIso_eq {Z : Scheme.{u}}
    (xbar : GeometricPoint X) (f : X ⟶ Y) (g : Y ⟶ Z) [IsSepClosed xbar.K] :
    finiteFiberMapCompIso xbar f g =
      Scheme.finiteEtaleFiberAtCongr (Category.assoc xbar.hom f g) := rfl

/-- After the canonical identity cast, the direct map is the identity on
fundamental groups, as an equality of continuous homomorphisms. -/
theorem directMap_id_cast (xbar : GeometricPoint X) :
    (autHom (finiteFiberMapIdIso xbar)).comp (directMap (𝟙 X) xbar) =
      ContinuousMonoidHom.id (Aut (finiteFiber xbar)) := by
  letI : IsAlgClosed xbar.K := xbar.isAlgClosed
  apply ContinuousMonoidHom.ext
  intro a
  apply Iso.ext
  have h : (directMap (𝟙 X) xbar a).hom ≫ (finiteFiberMapIdIso xbar).hom =
      (finiteFiberMapIdIso xbar).hom ≫ a.hom := directMap_id xbar a
  change (finiteFiberMapIdIso xbar).inv ≫
      (directMap (𝟙 X) xbar a).hom ≫ (finiteFiberMapIdIso xbar).hom = a.hom
  calc
    _ = (finiteFiberMapIdIso xbar).inv ≫ (finiteFiberMapIdIso xbar).hom ≫ a.hom :=
      congrArg (fun k ↦ (finiteFiberMapIdIso xbar).inv ≫ k) h
    _ = a.hom := (finiteFiberMapIdIso xbar).inv_hom_id_assoc a.hom

/-- After the canonical composition cast, the direct map of a composite is
the composite of the direct maps, as continuous homomorphisms. -/
theorem directMap_comp_cast {Z : Scheme.{u}} [ConnectedSpace Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) (xbar : GeometricPoint X) :
    (autHom (finiteFiberMapCompIso xbar f g)).comp
        ((directMap g (map xbar f)).comp (directMap f xbar)) =
      directMap (f ≫ g) xbar := by
  letI : IsAlgClosed xbar.K := xbar.isAlgClosed
  apply ContinuousMonoidHom.ext
  intro a
  apply Iso.ext
  have h : (directMap g (map xbar f) (directMap f xbar a)).hom ≫
        (finiteFiberMapCompIso xbar f g).hom =
      (finiteFiberMapCompIso xbar f g).hom ≫ (directMap (f ≫ g) xbar a).hom :=
    directMap_comp f g xbar a
  change (finiteFiberMapCompIso xbar f g).inv ≫
      (directMap g (map xbar f) (directMap f xbar a)).hom ≫
        (finiteFiberMapCompIso xbar f g).hom = (directMap (f ≫ g) xbar a).hom
  calc
    _ = (finiteFiberMapCompIso xbar f g).inv ≫ (finiteFiberMapCompIso xbar f g).hom ≫
        (directMap (f ≫ g) xbar a).hom :=
      congrArg (fun k ↦ (finiteFiberMapCompIso xbar f g).inv ≫ k) h
    _ = (directMap (f ≫ g) xbar a).hom :=
      (finiteFiberMapCompIso xbar f g).inv_hom_id_assoc _

/-- Restriction of finite continuous actions along the fundamental-group homomorphism of a scheme morphism. -/
noncomputable def fundamentalGroupRestriction (f : X ⟶ Y) (xbar : GeometricPoint X) :
    ContAction FintypeCat (Aut (finiteFiber (map xbar f))) ⥤
      ContAction FintypeCat (Aut (finiteFiber xbar)) :=
  ContAction.res FintypeCat (fundamentalGroupMap f xbar)

/-- Finite étale base change is compatible with restriction along the induced fundamental-group homomorphism. -/
theorem fundamentalGroupMap_catCommSq (f : X ⟶ Y) (xbar : GeometricPoint X) :
    Nonempty (CatCommSq (Scheme.finiteEtaleBaseChange f)
      (fiberAction (map xbar f)) (fiberAction xbar) (fundamentalGroupRestriction f xbar)) := sorry

theorem directMap_catCommSq (f : X ⟶ Y) (xbar : GeometricPoint X) :
    Nonempty (CatCommSq (Scheme.finiteEtaleBaseChange f)
      (fiberAction (map xbar f)) (fiberAction xbar)
      (ContAction.res FintypeCat (directMap f xbar))) :=
  fundamentalGroupMap_catCommSq f xbar

/-- For a connected scheme, stabilizers of geometric finite-fiber points form an open
neighborhood basis at the identity of the automorphism group of the finite-fiber functor. -/
theorem finiteFiber_nhds_one_has_basis_stabilizers
    {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X) :
    (nhds (1 : Aut (finiteFiber xbar))).HasBasis
        (fun _ : (Σ Y : FiniteEtale X, (finiteFiber xbar).obj Y) ↦ True)
        (fun p ↦ MulAction.stabilizer (Aut (finiteFiber xbar)) p.2) ∧
      ∀ (Y : FiniteEtale X) (y : (finiteFiber xbar).obj Y),
        IsOpen
          (MulAction.stabilizer (Aut (finiteFiber xbar)) y :
            Set (Aut (finiteFiber xbar))) := sorry

/-- The profinite automorphism group of the finite étale fiber functor at a geometric point. -/
noncomputable abbrev etaleFundamentalGroup (X : Scheme.{u})
    (xbar : GeometricPoint X) : ProfiniteGrp :=
  ProfiniteGrp.of (Aut xbar.finiteFiber)

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme

export GeometricPoint (etaleFundamentalGroup)

end AlgebraicGeometry.Scheme
