module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Nodal.Resolution

/-!
# The ambient nodal second Ext model

The enriched Hom complex of the periodic resolution, its degree-two window,
and the torsion quotient model `N[y] / xN`.

@stack 0EH2
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open IadicFiniteModuleSystem.Ext
open MvPowerSeries

noncomputable section

universe u

namespace IadicFiniteModuleSystem.Ext.Nodal

/-- The enriched module-valued Hom complex attached to the ambient periodic resolution and a
target module `N`. -/
@[stacks 0EH2 "ambient periodic Hom complex"]
abbrev ambientHomComplex (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    CochainComplex (ModuleCat (Ring k)) ℤ :=
  CochainComplex.HomComplex.moduleComplex (Ring k)
    (ambientProjectiveResolution k).cochainComplex
    ((CochainComplex.singleFunctor (ModuleCat (Ring k)) 0).obj N)

/-- Evaluation at `1` followed by the scalar-span map recovers a morphism from the regular
module. -/
theorem regularHom_evalOne_left_inv
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (f : regularModule k ⟶ N) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N (f.hom 1)) = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change r • f.hom 1 = f.hom r
  simpa only [smul_eq_mul, mul_one] using (f.hom.map_smul r (1 : Ring k)).symm

/-- The scalar-span map evaluates at `1` to its defining vector. -/
theorem regularHom_evalOne_right_inv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (z : N) :
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N z)).hom 1 = z := by
  exact LinearMap.toSpanSingleton_apply_one (Ring k) N z

/-- Evaluation at `1` is additive on morphisms from the regular module. -/
theorem regularHom_evalOne_map_add
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (f g : regularModule k ⟶ N) :
    (f + g).hom 1 = f.hom 1 + g.hom 1 := rfl

/-- Evaluation at `1` respects scalar multiplication on morphisms from the regular module. -/
theorem regularHom_evalOne_map_smul
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (r : Ring k) (f : regularModule k ⟶ N) :
    (r • f).hom 1 = r • f.hom 1 := rfl

/-- The canonical linear equivalence `Hom_A(A, N) ≃ N`, given by evaluation at `1`. -/
@[stacks 0EH2 "evaluation equivalence for the ambient regular module"]
noncomputable def regularHomEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (regularModule k ⟶ N) ≃ₗ[Ring k] N where
  toFun f := f.hom 1
  invFun z := ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N z)
  left_inv := regularHom_evalOne_left_inv k N
  right_inv := regularHom_evalOne_right_inv k N
  map_add' := regularHom_evalOne_map_add k N
  map_smul' := regularHom_evalOne_map_smul k N

/-- The degree identity selecting the unique component of a cochain into a complex concentrated
in degree zero. -/
theorem ambientCochainDegree_add (m : ℕ) :
    -(m : ℤ) + (m : ℤ) = 0 := neg_add_cancel _

/-- Every term of the chosen ambient projective resolution is the regular module. -/
theorem ambientProjectiveTerm_eq_regular
    (k : Type u) [Field k] (m : ℕ) :
    (ambientProjectiveResolution k).complex.X m = regularModule k := rfl

/-- The canonical identification of an ambient projective-resolution term with the regular
module. -/
@[stacks 0EH2 "regular terms of the ambient periodic projective resolution"]
noncomputable def ambientProjectiveTermIso
    (k : Type u) [Field k] (m : ℕ) :
    (ambientProjectiveResolution k).complex.X m ≅ regularModule k :=
  eqToIso (ambientProjectiveTerm_eq_regular k m)

/-- The underlying function that reads a degree-`m` enriched cochain as a morphism from the
regular module. -/
@[stacks 0EH2 "underlying evaluation map for an ambient Hom-complex degree"]
noncomputable def ambientCochainToRegularFun
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (ambientHomComplex k N).X (m : ℤ) → (regularModule k ⟶ N) :=
  fun z ↦
    (ambientProjectiveTermIso k m).inv ≫
      ((ambientProjectiveResolution k).cochainComplexXIso (-(m : ℤ)) m rfl).inv ≫
        CochainComplex.HomComplex.Cochain.toSingleEquiv
          (ambientCochainDegree_add m) z

/-- Reading an ambient Hom-complex degree as a regular-module morphism is additive. -/
theorem ambientCochainToRegularFun_map_add
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (z w : (ambientHomComplex k N).X (m : ℤ)) :
    ambientCochainToRegularFun k N m (z + w) =
      ambientCochainToRegularFun k N m z + ambientCochainToRegularFun k N m w := by
  unfold ambientCochainToRegularFun
  erw [(CochainComplex.HomComplex.Cochain.toSingleEquiv (ambientCochainDegree_add m)).map_add]
  simp only [Preadditive.comp_add]

/-- Reading an ambient Hom-complex degree as a regular-module morphism is linear. -/
theorem ambientCochainToRegularFun_map_smul
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (r : Ring k) (z : (ambientHomComplex k N).X (m : ℤ)) :
    ambientCochainToRegularFun k N m (r • z) =
      r • ambientCochainToRegularFun k N m z := by
  change (ambientProjectiveTermIso k m).inv ≫
      ((ambientProjectiveResolution k).cochainComplexXIso (-(m : ℤ)) m rfl).inv ≫
        ((r • z).v (-(m : ℤ)) 0 (ambientCochainDegree_add m) ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom) =
    r • ((ambientProjectiveTermIso k m).inv ≫
      ((ambientProjectiveResolution k).cochainComplexXIso (-(m : ℤ)) m rfl).inv ≫
        (z.v (-(m : ℤ)) 0 (ambientCochainDegree_add m) ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom))
  erw [CochainComplex.HomComplex.Cochain.smul_v]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- Read a degree-`m` enriched cochain linearly as a morphism from the regular module. -/
@[stacks 0EH2 "evaluation of an ambient Hom-complex degree"]
noncomputable def ambientCochainToRegular
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (ambientHomComplex k N).X (m : ℤ) →ₗ[Ring k] (regularModule k ⟶ N) where
  toFun := ambientCochainToRegularFun k N m
  map_add' := ambientCochainToRegularFun_map_add k N m
  map_smul' := ambientCochainToRegularFun_map_smul k N m

/-- The underlying function assembling a regular-module morphism into the corresponding
degree-`m` enriched cochain. -/
@[stacks 0EH2 "underlying assembly map for an ambient Hom-complex degree"]
noncomputable def regularToAmbientCochainFun
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (regularModule k ⟶ N) → (ambientHomComplex k N).X (m : ℤ) :=
  fun f ↦
    (CochainComplex.HomComplex.Cochain.toSingleEquiv
      (ambientCochainDegree_add m)).symm
        (((ambientProjectiveResolution k).cochainComplexXIso
          (-(m : ℤ)) m rfl).hom ≫ (ambientProjectiveTermIso k m).hom ≫ f)

/-- Assembly of regular-module morphisms into enriched cochains is additive. -/
theorem regularToAmbientCochainFun_map_add
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (f g : regularModule k ⟶ N) :
    regularToAmbientCochainFun k N m (f + g) =
      regularToAmbientCochainFun k N m f + regularToAmbientCochainFun k N m g := by
  simp only [regularToAmbientCochainFun, Preadditive.comp_add, map_add]
  rfl

/-- Assembly of regular-module morphisms into enriched cochains is linear. -/
theorem regularToAmbientCochainFun_map_smul
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (r : Ring k) (f : regularModule k ⟶ N) :
    regularToAmbientCochainFun k N m (r • f) =
      r • regularToAmbientCochainFun k N m f := by
  have hsmul (z : (ambientHomComplex k N).X (m : ℤ)) :
      CochainComplex.HomComplex.Cochain.toSingleEquiv (ambientCochainDegree_add m) (r • z) =
        r • CochainComplex.HomComplex.Cochain.toSingleEquiv (ambientCochainDegree_add m) z := by
    change (r • z).v (-(m : ℤ)) 0 (ambientCochainDegree_add m) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom =
      r • (z.v (-(m : ℤ)) 0 (ambientCochainDegree_add m) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom)
    erw [CochainComplex.HomComplex.Cochain.smul_v]
    simp only [Linear.smul_comp]
  apply (CochainComplex.HomComplex.Cochain.toSingleEquiv
    (K := (ambientProjectiveResolution k).cochainComplex) (X := N)
    (ambientCochainDegree_add m)).injective
  simp only [regularToAmbientCochainFun, hsmul, AddEquiv.apply_symm_apply, Linear.comp_smul]

/-- Assemble a regular-module morphism linearly into the corresponding degree-`m` enriched
cochain. -/
@[stacks 0EH2 "assembly of an ambient Hom-complex degree"]
noncomputable def regularToAmbientCochain
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (regularModule k ⟶ N) →ₗ[Ring k] (ambientHomComplex k N).X (m : ℤ) where
  toFun := regularToAmbientCochainFun k N m
  map_add' := regularToAmbientCochainFun_map_add k N m
  map_smul' := regularToAmbientCochainFun_map_smul k N m

/-- Assembly after evaluation is the identity on an ambient Hom-complex degree. -/
theorem regularToAmbientCochain_ambientCochainToRegular
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (z : (ambientHomComplex k N).X (m : ℤ)) :
    regularToAmbientCochain k N m (ambientCochainToRegular k N m z) = z := by
  simp only [regularToAmbientCochain, ambientCochainToRegular,
    regularToAmbientCochainFun, ambientCochainToRegularFun, LinearMap.coe_mk, AddHom.coe_mk,
    Iso.hom_inv_id_assoc, AddEquiv.symm_apply_apply]

/-- Evaluation after assembly is the identity on regular-module morphisms. -/
theorem ambientCochainToRegular_regularToAmbientCochain
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ)
    (f : regularModule k ⟶ N) :
    ambientCochainToRegular k N m (regularToAmbientCochain k N m f) = f := by
  simp only [regularToAmbientCochain, ambientCochainToRegular,
    regularToAmbientCochainFun, ambientCochainToRegularFun, LinearMap.coe_mk, AddHom.coe_mk,
    AddEquiv.apply_symm_apply, Iso.inv_hom_id_assoc]

/-- Degree-`m` enriched cochains are canonically equivalent to morphisms from the regular
module. -/
@[stacks 0EH2 "regular-module form of an ambient Hom-complex degree"]
noncomputable def ambientCochainRegularEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (ambientHomComplex k N).X (m : ℤ) ≃ₗ[Ring k] (regularModule k ⟶ N) where
  toFun := ambientCochainToRegular k N m
  invFun := regularToAmbientCochain k N m
  left_inv := regularToAmbientCochain_ambientCochainToRegular k N m
  right_inv := ambientCochainToRegular_regularToAmbientCochain k N m
  map_add' := (ambientCochainToRegular k N m).map_add
  map_smul' := (ambientCochainToRegular k N m).map_smul

/-- Each nonnegative degree of the ambient enriched Hom complex is canonically `N`. -/
@[stacks 0EH2 "terms of the ambient enriched Hom complex"]
noncomputable def ambientHomDegreeEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (ambientHomComplex k N).X (m : ℤ) ≃ₗ[Ring k] N :=
  (ambientCochainRegularEquiv k N m).trans (regularHomEquiv k N)

/-- The module-category isomorphism underlying the degreewise ambient Hom-complex
identification. -/
@[stacks 0EH2 "module terms of the ambient enriched Hom complex"]
noncomputable def ambientHomDegreeIso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (m : ℕ) :
    (ambientHomComplex k N).X (m : ℤ) ≅ N :=
  (ambientHomDegreeEquiv k N m).toModuleIso

/-- The actual degree-two short window of the enriched Hom complex. -/
@[stacks 0EH2 "degree-two window of the ambient Hom complex"]
noncomputable abbrev ambientHomExt2Window
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    ShortComplex (ModuleCat (Ring k)) :=
  (ambientProjectiveResolution k).extHomWindow N 2

/-- The canonical linear computation of ambient Ext as homology of the enriched Hom complex
associated to the explicit periodic projective resolution. -/
@[stacks 0EH2 "ambient Ext computation from the periodic resolution"]
noncomputable def ambientExtComputation
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Ext (quotientModule k) N 2 ≃ₗ[Ring k]
      (ambientHomExt2Window k N).homology :=
  (ambientProjectiveResolution k).extLinearEquivWindowHomology

/-- The numerator `N[y]` in the ambient `Ext²` computation, for an arbitrary target module
`N`. -/
@[stacks 0EH2 "y-torsion numerator in the ambient second Ext computation"]
abbrev yTorsion (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Submodule (Ring k) N :=
  Submodule.torsionBy (Ring k) N (y k)

/-- Multiplication by `y` vanishes on the distinguished quotient module `A / (y)`. -/
@[stacks 0EH2 "y acts trivially on the nodal quotient module"]
theorem y_smul_quotientModule_eq_zero
    (k : Type u) [Field k] (z : quotientModule k) :
    y k • z = 0 := sorry

/-- Every element of `A / (y)` is killed by `y`. -/
@[stacks 0EH2 "y-torsion of the nodal quotient module"]
theorem yTorsion_quotientModule_eq_top (k : Type u) [Field k] :
    yTorsion k (quotientModule k) = ⊤ := sorry

/-- The submodule `xN` in the ambient `Ext²` computation. -/
@[stacks 0EH2 "x-multiples in the ambient second Ext computation"]
abbrev xMultiples (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Submodule (Ring k) N :=
  idealX k • (⊤ : Submodule (Ring k) N)

/-- The relation `x * y = 0` places `xN` inside the `y`-torsion of every nodal-ring module. -/
@[stacks 0EH2 "x-multiples lie in y-torsion"]
theorem xMultiples_le_yTorsion (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    xMultiples k N ≤ yTorsion k N := sorry

/-- Scalar multiplication by `x` followed by scalar multiplication by `y` is zero on `N`. -/
theorem ambientExt2Differentials_zero
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (DistribSMul.toLinearMap (Ring k) N (y k)).comp
      (DistribSMul.toLinearMap (Ring k) N (x k)) = 0 := sorry

/-- The degree-two cochain window `N ⟶[x] N ⟶[y] N` obtained from the ambient periodic
resolution. -/
@[stacks 0EH2 "ambient degree-two Ext cochain window"]
def ambientExt2Window (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    ShortComplex (ModuleCat (Ring k)) :=
  ShortComplex.moduleCatMk
    (DistribSMul.toLinearMap (Ring k) N (x k))
    (DistribSMul.toLinearMap (Ring k) N (y k))
    (ambientExt2Differentials_zero k N)

/-- The left object of the degree-two Hom window is its degree-one term. -/
theorem ambientHomWindowX1_eq
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₁ = (ambientHomComplex k N).X (1 : ℤ) := by
  exact congrArg (ambientHomComplex k N).X
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 1 2 from rfl))

/-- The middle object of the degree-two Hom window is its degree-two term. -/
theorem ambientHomWindowX2_eq
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₂ = (ambientHomComplex k N).X (2 : ℤ) := rfl

/-- The right object of the degree-two Hom window is its degree-three term. -/
theorem ambientHomWindowX3_eq
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₃ = (ambientHomComplex k N).X (3 : ℤ) := by
  exact congrArg (ambientHomComplex k N).X
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 2 3 from rfl))

/-- The left component of the explicit ambient window identification. -/
@[stacks 0EH2 "left component of the ambient Ext window identification"]
noncomputable def ambientWindowX1Iso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₁ ≅ N :=
  eqToIso (ambientHomWindowX1_eq k N) ≪≫ ambientHomDegreeIso k N 1

/-- The middle component of the explicit ambient window identification. -/
@[stacks 0EH2 "middle component of the ambient Ext window identification"]
noncomputable def ambientWindowX2Iso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₂ ≅ N :=
  eqToIso (ambientHomWindowX2_eq k N) ≪≫ ambientHomDegreeIso k N 2

/-- The right component of the explicit ambient window identification.

The enriched Hom differential from degree two to degree three is negative
precomposition. Consequently the comparison with the unsigned scalar
multiplication window uses the negative of evaluation in degree three. -/
@[stacks 0EH2 "right component of the ambient Ext window identification"]
noncomputable def ambientWindowX3Iso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).X₃ ≅ N :=
  let e := eqToIso (ambientHomWindowX3_eq k N) ≪≫ ambientHomDegreeIso k N 3
  { hom := -e.hom
    inv := -e.inv
    hom_inv_id := by simp
    inv_hom_id := by simp }

/-- Evaluation at `1` identifies the first enriched Hom differential with multiplication by
`x`. -/
theorem ambientWindowIso_comm_f
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientWindowX1Iso k N).hom ≫ (ambientExt2Window k N).f =
      (ambientHomExt2Window k N).f ≫ (ambientWindowX2Iso k N).hom := sorry

/-- Evaluation at `1` identifies the second enriched Hom differential with multiplication by
`-y`. The compensating negation in degree three gives the unsigned `y` square. -/
theorem ambientWindowIso_comm_g
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientWindowX2Iso k N).hom ≫ (ambientExt2Window k N).g =
      (ambientHomExt2Window k N).g ≫ (ambientWindowX3Iso k N).hom := sorry

/-- The degree-two enriched Hom window is canonically the explicit scalar-multiplication window
`N ⟶[x] N ⟶[y] N`. -/
@[stacks 0EH2 "explicit form of the ambient degree-two Hom window"]
noncomputable def ambientWindowIso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    ambientHomExt2Window k N ≅ ambientExt2Window k N :=
  ShortComplex.isoMk (ambientWindowX1Iso k N)
    (ambientWindowX2Iso k N) (ambientWindowX3Iso k N)
    (ambientWindowIso_comm_f k N) (ambientWindowIso_comm_g k N)

/-- The homology isomorphism induced by the explicit identification of the two degree-two
windows. -/
@[stacks 0EH2 "homology comparison for the ambient degree-two Hom window"]
noncomputable def ambientWindowHomologyIso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).homology ≅ (ambientExt2Window k N).homology :=
  ShortComplex.homologyMapIso (ambientWindowIso k N)

/-- The linear equivalence underlying the ambient degree-two window comparison in homology. -/
@[stacks 0EH2 "linear homology comparison for the ambient degree-two Hom window"]
noncomputable def ambientWindowHomologyEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientHomExt2Window k N).homology ≃ₗ[Ring k]
      (ambientExt2Window k N).homology :=
  (ambientWindowHomologyIso k N).toLinearEquiv

/-- The boundary map `N ⟶ N[y]` induced by multiplication by `x`. -/
@[stacks 0EH2 "boundary map in the ambient second Ext computation"]
abbrev ambientBoundaryMap (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    N →ₗ[Ring k] yTorsion k N :=
  (ambientExt2Window k N).moduleCatToCycles

/-- The submodule of degree-two boundaries inside `N[y]`. -/
@[stacks 0EH2 "boundaries in the ambient second Ext computation"]
abbrev ambientBoundaries (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Submodule (Ring k) (yTorsion k N) :=
  LinearMap.range (ambientBoundaryMap k N)

/-- The degree-two boundaries agree with `xN`, viewed inside `N[y]`. -/
@[stacks 0EH2 "ambient degree-two boundaries are x-multiples"]
theorem ambientBoundaries_eq_comap_xMultiples
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    ambientBoundaries k N = (xMultiples k N).comap (yTorsion k N).subtype := sorry

/-- The source-faithful model `N[y] / xN` for the ambient second Ext group, expressed as
cycles modulo boundaries. -/
@[stacks 0EH2 "torsion quotient model for the ambient second Ext group"]
abbrev Ext2Model (k : Type u) [Field k] (N : ModuleCat (Ring k)) : Type u :=
  yTorsion k N ⧸ ambientBoundaries k N

/-- The canonical homology object of the ambient degree-two window is the explicit model
`N[y] / xN`. -/
@[stacks 0EH2 "ambient degree-two homology model"]
noncomputable def ambientExt2HomologyIso
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientExt2Window k N).homology ≅ ModuleCat.of (Ring k) (Ext2Model k N) :=
  (ambientExt2Window k N).moduleCatHomologyIso

/-- The linear equivalence underlying the ambient degree-two homology identification. -/
@[stacks 0EH2 "linear form of the ambient second Ext homology model"]
noncomputable def ambientExt2HomologyEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (ambientExt2Window k N).homology ≃ₗ[Ring k] Ext2Model k N :=
  (ambientExt2HomologyIso k N).toLinearEquiv

end IadicFiniteModuleSystem.Ext.Nodal
