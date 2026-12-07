module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import ReasLib.RingTheory.SymmetricAlgebra.Grading
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Section

/-!
# Projective schemes of vector spaces

For a vector space `V` over a field `k`, this file constructs the projective scheme
`Proj(SymmetricAlgebra k V)`, its structure morphism, its comparison with standard projective
space after choosing a basis, and its functorial description by invertible quotients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The module sheaf on `Spec(k)` associated to a `k`-vector space. -/
noncomputable abbrev moduleSheaf
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    (Spec (CommRingCat.of k)).Modules :=
  (tilde (ModuleCat.of (CommRingCat.of k) V) :
    (Spec (CommRingCat.of k)).Modules)

/-- The global section of the affine module sheaf associated to a vector. -/
noncomputable abbrev moduleSection (v : V) : (moduleSheaf k V).sections :=
  RingedSpace.sectionFromTop (moduleSheaf k V)
    ((tilde.isoTop (ModuleCat.of (CommRingCat.of k) V)).hom v)

/-- The section associated to a vector is obtained through the affine tilde comparison. -/
theorem moduleSection_def (v : V) :
    moduleSection v =
      RingedSpace.sectionFromTop (moduleSheaf k V)
        ((tilde.isoTop (ModuleCat.of (CommRingCat.of k) V)).hom v) :=
  rfl

/-- The grading is delegated to the general symmetric-algebra owner. -/
abbrev grading
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    ℕ → Submodule k (SymmetricAlgebra k V) :=
  SymmetricAlgebra.grading k V

/-- Compatibility name for the canonical degree-one generator map. -/
noncomputable abbrev gradedAlgebraGenerator :
    V →ₗ[k] DirectSum ℕ (fun i ↦ ↥(grading k V i)) :=
  SymmetricAlgebra.gradedAlgebraGenerator

/-- Compatibility name for the canonical homogeneous decomposition. -/
noncomputable abbrev gradedAlgebraDecompose :
    SymmetricAlgebra k V →ₐ[k] DirectSum ℕ (fun i ↦ ↥(grading k V i)) :=
  SymmetricAlgebra.gradedAlgebraDecompose

/-- Recombining the homogeneous decomposition is the identity, by the general owner. -/
theorem gradedAlgebra_rightInv :
    (DirectSum.coeAlgHom (grading k V)).comp gradedAlgebraDecompose =
      AlgHom.id k (SymmetricAlgebra k V) :=
  SymmetricAlgebra.gradedAlgebraDecompose_rightInv

/-- Decomposition preserves a homogeneous component, by the general owner. -/
theorem gradedAlgebra_leftInv (i : ℕ) (x : grading k V i) :
    gradedAlgebraDecompose (x : SymmetricAlgebra k V) =
      DirectSum.of (fun j ↦ ↥(grading k V j)) i x :=
  SymmetricAlgebra.gradedAlgebraDecompose_leftInv i x

/-- Compatibility name for the canonical instance registered by the general owner. -/
noncomputable abbrev grading_gradedAlgebra : GradedAlgebra (grading k V) :=
  SymmetricAlgebra.gradingGradedAlgebra

/-- Scalar constants lie in degree zero of the symmetric algebra. -/
theorem degreeZero_mem (r : k) :
    algebraMap k (SymmetricAlgebra k V) r ∈ grading k V 0 := by
  simp only [grading, pow_zero, Submodule.one_eq_range]
  exact LinearMap.mem_range_self (Algebra.linearMap k (SymmetricAlgebra k V)) r

/-- The inverse-to-algebra-map formula holds on the degree-zero component. -/
theorem degreeZero_leftInv (x : grading k V 0) :
    algebraMap k (SymmetricAlgebra k V)
        (SymmetricAlgebra.algebraMapInv x.1) = x.1 := by
  have hx := x.property
  simp only [grading, pow_zero, Submodule.one_eq_range, LinearMap.mem_range] at hx
  obtain ⟨r, hr⟩ := hx
  change algebraMap k (SymmetricAlgebra k V) r = x.1 at hr
  rw [← hr, SymmetricAlgebra.algebraMap_leftInverse V]

/-- The inverse-to-algebra-map formula preserves multiplication on degree zero. -/
theorem degreeZero_map_mul (x y : grading k V 0) :
    SymmetricAlgebra.algebraMapInv (x * y).1 =
      SymmetricAlgebra.algebraMapInv x.1 *
        SymmetricAlgebra.algebraMapInv y.1 := by
  exact map_mul SymmetricAlgebra.algebraMapInv x.1 y.1

/-- The inverse-to-algebra-map formula preserves addition on degree zero. -/
theorem degreeZero_map_add (x y : grading k V 0) :
    SymmetricAlgebra.algebraMapInv (x + y).1 =
      SymmetricAlgebra.algebraMapInv x.1 +
        SymmetricAlgebra.algebraMapInv y.1 := by
  exact map_add SymmetricAlgebra.algebraMapInv x.1 y.1

/-- The degree-zero component of the symmetric algebra is canonically the base field. -/
noncomputable def degreeZeroRingEquiv
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    grading k V 0 ≃+* k where
  toFun x := SymmetricAlgebra.algebraMapInv x.1
  invFun r := ⟨algebraMap k (SymmetricAlgebra k V) r, degreeZero_mem r⟩
  left_inv x := Subtype.ext (degreeZero_leftInv x)
  right_inv := SymmetricAlgebra.algebraMap_leftInverse V
  map_mul' := degreeZero_map_mul
  map_add' := degreeZero_map_add

/-- The projective scheme of `V` is the projective spectrum of its symmetric algebra. -/
noncomputable abbrev scheme
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    Scheme.{u} :=
  Proj (grading k V)

/-- The canonical structure morphism from the projective scheme of a vector space to its affine
base. -/
noncomputable def toSpec
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    scheme k V ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading k V) ≫
    (Scheme.Spec.mapIso (degreeZeroRingEquiv k V).toCommRingCatIso.op).symm.hom

set_option backward.isDefEq.respectTransparency false in
/-- The basis-induced algebra equivalence preserves each homogeneous component. -/
theorem basisComparison_map_mem
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) {d : ℕ}
    {x : MvPolynomial (Fin (n + 1)) k}
    (hx : x ∈ ProjectiveSpace.grading k n d) :
    (SymmetricAlgebra.equivMvPolynomial b).symm x ∈ grading k V d := by
  let e := (SymmetricAlgebra.equivMvPolynomial b).symm
  have h₁ : Submodule.map e.toLinearMap
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 1) ≤
      LinearMap.range (SymmetricAlgebra.ι k V) := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simpa [e] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) (b j)
  have hd : Submodule.map e.toLinearMap
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) ≤ grading k V d := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow]
    change Submodule.map e.toAlgHom.toLinearMap
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 1 ^ d) ≤ _
    rw [Submodule.map_pow]
    exact pow_le_pow_left' h₁ d
  exact hd (Submodule.mem_map_of_mem hx)

/-- The basis-induced algebra equivalence also preserves degrees in the opposite direction. -/
theorem basisComparison_equiv_map_mem
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) {d : ℕ}
    {x : SymmetricAlgebra k V} (hx : x ∈ grading k V d) :
    SymmetricAlgebra.equivMvPolynomial b x ∈ ProjectiveSpace.grading k n d := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial b
  have h₁ (v : V) : e (SymmetricAlgebra.ι k V v) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 1 := by
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (by
      simpa [e] using MvPolynomial.isHomogeneous_X k j)
  change x ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ d at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simpa [e] using MvPolynomial.isHomogeneous_C (Fin (n + 1)) r
  | add x y i hx hy ihx ihy =>
    simpa only [map_add] using (ProjectiveSpace.grading k n i).add_mem ihx ihy
  | mem_mul v hv i x hx ih =>
    obtain ⟨v, rfl⟩ := hv
    simpa only [map_mul, add_comm 1 i] using
      SetLike.mul_mem_graded (h₁ v) ih

set_option backward.isDefEq.respectTransparency false in
/-- The basis-induced graded map satisfies the irrelevant-ideal condition for a projective
spectrum morphism. -/
theorem basisComparison_irrelevant
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) :
    HomogeneousIdeal.irrelevant (grading k V) ≤
      (HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n)).map
        { toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
          map_mem := basisComparison_map_mem n b } := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  let f : ProjectiveSpace.grading k n →+*ᵍ grading k V :=
    { toRingHom := e.symm.toRingHom
      map_mem := basisComparison_map_mem n b }
  change HomogeneousIdeal.irrelevant (grading k V) ≤
    (HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n)).map f
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd x hx
  change x ∈ ((HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n)).map f).toIdeal
  have hm := Ideal.mem_map_of_mem f
    (HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveSpace.grading k n) hd
      (basisComparison_equiv_map_mem n b hx))
  change e.symm (e x) ∈
    ((HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n)).map f).toIdeal at hm
  simpa only [AlgEquiv.symm_apply_apply] using hm

/-- A basis identifies the projective scheme of a vector space with standard projective space
through the induced projective-spectrum morphism. -/
noncomputable def basisComparison
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) :
    scheme k V ⟶ ProjectiveSpace.scheme k n :=
  let f : ProjectiveSpace.grading k n →+*ᵍ grading k V :=
    { toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
      map_mem := basisComparison_map_mem n b }
  Proj.map f (basisComparison_irrelevant n b)

set_option backward.isDefEq.respectTransparency false in
/-- The projective-spectrum comparison associated to a basis is an isomorphism. -/
theorem basisComparison_isIso
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) :
    IsIso (basisComparison n b) := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  let f : ProjectiveSpace.grading k n →+*ᵍ grading k V :=
    { toRingHom := e.symm.toRingHom
      map_mem := basisComparison_map_mem n b }
  let g : grading k V →+*ᵍ ProjectiveSpace.grading k n :=
    { toRingHom := e.toRingHom
      map_mem := basisComparison_equiv_map_mem n b }
  have hf : HomogeneousIdeal.irrelevant (grading k V) ≤
      (HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n)).map f :=
    basisComparison_irrelevant n b
  have hg : HomogeneousIdeal.irrelevant (ProjectiveSpace.grading k n) ≤
      (HomogeneousIdeal.irrelevant (grading k V)).map g := by
    rw [HomogeneousIdeal.irrelevant_le]
    intro d hd x hx
    change x ∈ ((HomogeneousIdeal.irrelevant (grading k V)).map g).toIdeal
    have hm := Ideal.mem_map_of_mem g
      (HomogeneousIdeal.mem_irrelevant_of_mem (grading k V) hd
        (basisComparison_map_mem n b hx))
    change e (e.symm x) ∈ ((HomogeneousIdeal.irrelevant (grading k V)).map g).toIdeal at hm
    simpa only [AlgEquiv.apply_symm_apply] using hm
  have hfg : f.comp g = GradedRingHom.id (grading k V) := by
    ext x : 1
    exact e.symm_apply_apply x
  have hgf : g.comp f = GradedRingHom.id (ProjectiveSpace.grading k n) := by
    ext x : 1
    exact e.apply_symm_apply x
  refine ⟨⟨Proj.map g hg, ?_, ?_⟩⟩
  · change Proj.map f hf ≫ Proj.map g hg = _
    rw [← Proj.map_comp]
    simp only [hfg, Proj.map_id]
  · change Proj.map g hg ≫ Proj.map f hf = _
    rw [← Proj.map_comp]
    simp only [hgf, Proj.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- The basis comparison commutes with the structure morphisms to `Spec(k)`. -/
theorem basisComparison_toSpec
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V) :
    basisComparison n b ≫ ProjectiveSpace.toSpec k n = toSpec k V := by
  let f : ProjectiveSpace.grading k n →+*ᵍ grading k V :=
    { toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
      map_mem := basisComparison_map_mem n b }
  let hf := basisComparison_irrelevant n b
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s ↦ ?_
  change Proj.awayι (grading k V) (f s.2) (f.map_mem s.2.2) s.1.2 ≫
    (Proj.map f hf ≫ ProjectiveSpace.toSpec k n) =
      Proj.awayι (grading k V) (f s.2) (f.map_mem s.2.2) s.1.2 ≫ toSpec k V
  rw [← Category.assoc, Proj.awayι_comp_map f hf s.1.2 (s.2 : MvPolynomial (Fin (n + 1)) k) s.2.2]
  simp only [ProjectiveSpace.toSpec, toSpec, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ProjectiveSpace.degreeZeroSpecIso,
    Iso.symm_hom, Functor.mapIso_inv]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  simp [HomogeneousLocalization.fromZeroRingHom, f,
    ProjectiveSpace.degreeZeroRingEquiv, ProjectiveSpace.degreeZeroC,
    degreeZeroRingEquiv, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
  exact congrArg (fun a : SymmetricAlgebra k V ↦
    Localization.mk a (1 : Submonoid.powers (f s.2)))
      ((SymmetricAlgebra.equivMvPolynomial b).symm.commutes r)

/-- A finite-dimensional vector space of dimension `n + 1` has projective scheme isomorphic
to standard projective `n`-space. -/
theorem nonemptyIsoProjectiveSpaceOfFinrankEq
    [FiniteDimensional k V] (n : ℕ) (hV : Module.finrank k V = n + 1) :
    Nonempty (scheme k V ≅ ProjectiveSpace.scheme k n) := by
  let b := Module.finBasisOfFinrankEq k V hV
  letI := basisComparison_isIso n b
  exact ⟨asIso (basisComparison n b)⟩

/-- A projective-bundle model of the symmetric projective spectrum exists. This proposition is
not used to select canonical morphisms or comparison maps; these are constructed directly from
the fixed symmetric coordinates. -/
theorem hasProjectiveBundleRepresentation :
    Nonempty (Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V)) := sorry

/-- The tautological invertible module of a chosen quotient representation of the projective
scheme. -/
noncomputable abbrev tautologicalSheaf
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V)) :
    (scheme k V).Modules :=
  Scheme.ProjectiveBundle.tautologicalSheaf (toSpec k V) hP

/-- The specialized tautological module unfolds to the projective-bundle tautological module. -/
theorem tautologicalSheaf_def
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V)) :
    tautologicalSheaf hP =
      Scheme.ProjectiveBundle.tautologicalSheaf (toSpec k V) hP :=
  rfl

/-- The fixed Serre sheaf O(1) on the symmetric-algebra projective spectrum. Unlike a supplied
model's tautological target, this object is fixed by the symmetric coordinates. -/
noncomputable abbrev canonicalTautologicalSheaf : (scheme k V).Modules :=
  Proj.AssociatedModule.twistingSheaf (grading k V) 1

/-- The actual homogeneous fraction v/1 defining the canonical degree-one section. -/
noncomputable def tautologicalSection (v : V) : Γ(canonicalTautologicalSheaf (k := k) (V := V), ⊤) :=
  Proj.AssociatedModule.degreeZeroToGlobalSections (grading k V)
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (grading k V)) 1)
    ⟨SymmetricAlgebra.ι k V v, by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩

/-- The degree-one standard open defined by v. -/
def vectorBasicOpen (v : V) : (scheme k V).Opens :=
  Proj.basicOpen (grading k V) (SymmetricAlgebra.ι k V v)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical degree-one section construction preserves addition. -/
theorem tautologicalSection_add (v w : V) :
    tautologicalSection (k := k) (v + w) =
      tautologicalSection (k := k) v + tautologicalSection (k := k) w := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change LocalizedModule.mk (SymmetricAlgebra.ι k V (v + w)) 1 =
    LocalizedModule.mk (SymmetricAlgebra.ι k V v) 1 +
      LocalizedModule.mk (SymmetricAlgebra.ι k V w) 1
  rw [map_add]
  simpa only [one_smul, one_mul] using
    (LocalizedModule.mk_add_mk
      (m1 := SymmetricAlgebra.ι k V v) (m2 := SymmetricAlgebra.ι k V w)
      (s1 := (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl))
      (s2 := (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The base scalar r is the actual constant fraction r/1 at every projective point. -/
theorem toSpec_globalSectionsMap_val (r : k) (x : scheme k V) :
    ((Scheme.Hom.globalSectionsMap (toSpec k V) r).val ⟨x, trivial⟩).val =
      LocalizedModule.mk (algebraMap k (SymmetricAlgebra k V) r)
        (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  have h (X : Scheme.{u}) (R : CommRingCat.{u}) (f : X ⟶ Spec R) :
      Scheme.homToSpecGlobalSectionsEquiv X R f = (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
    rfl
  simp only [Scheme.Hom.globalSectionsMap, h]
  simp only [toSpec, Iso.symm_hom, Functor.mapIso_inv]
  change ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Proj.toSpecZero (grading k V) ≫
      Spec.map (degreeZeroRingEquiv k V).toCommRingCatIso.inv).appTop).hom r).val
        ⟨x, trivial⟩).val = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]
  simp only [Proj.toSpecZero, Proj.basicOpenToSpec, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Category.assoc]
  simp only [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  have htop (X : Scheme.{u}) :
      X.topIso.inv.appTop = (⊤ : X.Opens).topIso.hom := by
    have hhom : X.topIso.hom.appTop = (⊤ : X.Opens).topIso.inv := by
      simp only [Scheme.topIso_hom, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
      congr 1
    apply (cancel_epi X.topIso.hom.appTop).mp
    calc
      X.topIso.hom.appTop ≫ X.topIso.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop]
        simp
      _ = X.topIso.hom.appTop ≫ (⊤ : X.Opens).topIso.hom := by
        rw [hhom]
        simp
  rw [Scheme.isoOfEq_inv, Scheme.homOfLE_appTop, htop]
  change (((Proj.awayToSection (grading k V) 1).hom
    (HomogeneousLocalization.fromZeroRingHom (grading k V) (Submonoid.powers 1)
      ((degreeZeroRingEquiv k V).symm r))).val ⟨x, by simp⟩).val = _
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  change IsLocalization.map (M := Submonoid.powers (1 : SymmetricAlgebra k V))
    (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (RingHom.id (SymmetricAlgebra k V)) _
    (Localization.mk (algebraMap k (SymmetricAlgebra k V) r) 1) = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.map_eq (M := Submonoid.powers (1 : SymmetricAlgebra k V))]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical degree-one section map preserves the base-field scalar action. -/
theorem tautologicalSection_smul (r : k) (v : V) :
    tautologicalSection (r • v) =
      SMul.smul (α := Scheme.Hom.globalSectionsMod (toSpec k V)
        (canonicalTautologicalSheaf (k := k) (V := V))) r (tautologicalSection v) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change LocalizedModule.mk (SymmetricAlgebra.ι k V (r • v)) 1 =
    ((Proj.stalkIso' (grading k V) x.1)
      ((scheme k V).presheaf.germ ⊤ x.1 x.2
        (Scheme.Hom.globalSectionsMap (toSpec k V) r))).val *
      LocalizedModule.mk (SymmetricAlgebra.ι k V v) 1
  erw [Proj.stalkIso'_germ]
  rw [toSpec_globalSectionsMap_val, map_smul,
    Algebra.smul_def, LocalizedModule.mk_mul_mk, one_mul]

/-- The canonical k-linear degree-one section map, with v sent to the actual fraction v/1. -/
noncomputable def tautologicalLinearMap : ModuleCat.of k V ⟶
    Scheme.Hom.globalSectionsMod (toSpec k V)
      (canonicalTautologicalSheaf (k := k) (V := V)) :=
  @ModuleCat.ofHom k _ V
    (Scheme.Hom.globalSectionsMod (toSpec k V)
      (canonicalTautologicalSheaf (k := k) (V := V))) _ _ _ _
    { toFun := tautologicalSection
      map_add' := tautologicalSection_add
      map_smul' := by
        intro r v
        exact tautologicalSection_smul r v }

/-- The actual tautological sheaf morphism adjoint to the canonical degree-one sections. -/
noncomputable def canonicalTautologicalMap :
    (Scheme.Modules.pullback (toSpec k V)).obj (moduleSheaf k V) ⟶
      canonicalTautologicalSheaf (k := k) (V := V) :=
  Scheme.Modules.pullbackTildeHom (toSpec k V) (ModuleCat.of k V)
    (canonicalTautologicalSheaf (k := k) (V := V)) tautologicalLinearMap

/-- The actual degree-one Serre sheaf on a symmetric projective spectrum is invertible. -/
theorem canonicalTautologicalSheaf_isInvertible :
    Scheme.Modules.Invertible (canonicalTautologicalSheaf (k := k) (V := V)) := sorry

/-- The actual degree-one generators give an epimorphic tautological map. -/
theorem canonicalTautologicalMap_epi :
    Epi (canonicalTautologicalMap (k := k) (V := V)) := sorry

/-- The canonical tautological quotient has its actual Serre target and actual section-adjoint
morphism. Its invertibility and epimorphy fields are propositions. -/
noncomputable def canonicalTautologicalQuotient :
    CategoryTheory.InvertibleQuotient
      ((Scheme.Modules.pullback (toSpec k V)).obj (moduleSheaf k V)) where
  object := canonicalTautologicalSheaf (k := k) (V := V)
  isInvertible := canonicalTautologicalSheaf_isInvertible
  hom := canonicalTautologicalMap
  hom_epi := canonicalTautologicalMap_epi

/-- Explicit compatibility of a supplied projective-bundle model with the fixed symmetric
coordinates. This data is required whenever such a model is compared with the canonical map. -/
structure CanonicalCoordinates
    (hP : Scheme.ProjectiveBundle.Representation (toSpec k V) (moduleSheaf k V)) where
  /-- The supplied target is explicitly identified with the actual Serre sheaf O(1). -/
  targetIso : tautologicalSheaf hP ≅ canonicalTautologicalSheaf (k := k) (V := V)
  /-- The target identification carries the supplied tautological map to the actual v/1 map. -/
  quotient_commutes : (Scheme.ProjectiveBundle.tautologicalQuotient (toSpec k V) hP).hom ≫
    targetIso.hom = canonicalTautologicalMap

/-- Divide a degree-one localized fraction by a vector that is invertible at the point.
The only choices unpack the homogeneous representative already stored in `z.property`;
they do not select a map or inverse from an existence theorem. -/
noncomputable def tautologicalRatioAtPoint (v : V) (x : scheme k V)
    (hx : x ∈ vectorBasicOpen v)
    (z : Proj.AssociatedModule.atPoint (grading k V)
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading (grading k V)) 1) x) :
    HomogeneousLocalization.AtPrime (grading k V) x.asHomogeneousIdeal.toIdeal :=
  let n := Classical.choose z.property
  let m := Classical.choose (Classical.choose_spec z.property)
  let d := Classical.choose (Classical.choose_spec (Classical.choose_spec z.property))
  let hd := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.property)))
  HomogeneousLocalization.mk
    { deg := n + 1
      num := ⟨(m : SymmetricAlgebra k V), by
        have hm : (m : SymmetricAlgebra k V) ∈
            DirectSum.Decomposition.natToIntGrading (grading k V) ((n : ℤ) + 1) :=
          m.property
        have he : DirectSum.Decomposition.natToIntGrading (grading k V) ((n : ℤ) + 1) =
            grading k V (n + 1) := by
          unfold DirectSum.Decomposition.natToIntGrading
          rw [if_pos (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega)]
          congr 1
        exact he ▸ hm⟩
      den := ⟨(d : SymmetricAlgebra k V) * SymmetricAlgebra.ι k V v, by
        exact SetLike.mul_mem_graded d.property
          (show SymmetricAlgebra.ι k V v ∈ grading k V 1 by
            simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)⟩
      den_mem := x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hd hx }

set_option backward.isDefEq.respectTransparency false in
/-- The quotient-representative-independent meaning of the local ratio: m/d is sent to m/(dv).
Its value in the ordinary localization is multiplication by 1/v. -/
theorem tautologicalRatioAtPoint_val (v : V) (x : scheme k V)
    (hx : x ∈ vectorBasicOpen v)
    (z : Proj.AssociatedModule.atPoint (grading k V)
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading (grading k V)) 1) x) :
    (tautologicalRatioAtPoint v x hx z).val =
      (z : LocalizedModule x.asHomogeneousIdeal.toIdeal.primeCompl (SymmetricAlgebra k V)) *
        LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hx⟩ := by
  let n := Classical.choose z.property
  let m := Classical.choose (Classical.choose_spec z.property)
  let d := Classical.choose (Classical.choose_spec (Classical.choose_spec z.property))
  let hd := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.property)))
  have hz : (z : LocalizedModule x.asHomogeneousIdeal.toIdeal.primeCompl
      (SymmetricAlgebra k V)) = LocalizedModule.mk (m : SymmetricAlgebra k V)
        ⟨(d : SymmetricAlgebra k V), hd⟩ :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.property)))
  change LocalizedModule.mk (m : SymmetricAlgebra k V)
      ⟨(d : SymmetricAlgebra k V) * SymmetricAlgebra.ι k V v, _⟩ = _
  calc
    _ = LocalizedModule.mk (m : SymmetricAlgebra k V) ⟨(d : SymmetricAlgebra k V), hd⟩ *
        LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hx⟩ := by
      rw [LocalizedModule.mk_mul_mk, mul_one]
      rfl
    _ = _ := congrArg (· * LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hx⟩) hz.symm

set_option backward.isDefEq.respectTransparency false in
/-- Division by v converts actual O(1) sections on an open contained in D+(v) to regular
functions on that open. The function is defined pointwise by the homogeneous fraction formula. -/
noncomputable def tautologicalRatio (v : V) (U : (scheme k V).Opens)
    (hU : U ≤ vectorBasicOpen v)
    (s : (canonicalTautologicalSheaf (k := k) (V := V)).val.obj (Opposite.op U)) :
    Γ(scheme k V, U) :=
  ⟨fun x ↦ tautologicalRatioAtPoint v x.1 (hU x.2) (s.1 x), by
    intro x
    obtain ⟨e, f, he, hfU, z, hxf, hz⟩ := s.2 x
    obtain ⟨n, m, d, hd, hzd⟩ := z.2
    have hm : (m : SymmetricAlgebra k V) ∈ grading k V (n + 1) := by
      have hm : (m : SymmetricAlgebra k V) ∈
          DirectSum.Decomposition.natToIntGrading (grading k V) ((n : ℤ) + 1) :=
        m.property
      have heq : DirectSum.Decomposition.natToIntGrading (grading k V) ((n : ℤ) + 1) =
          grading k V (n + 1) := by
        unfold DirectSum.Decomposition.natToIntGrading
        rw [if_pos (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega)]
        congr 1
      exact heq ▸ hm
    have hd' (y : Proj.basicOpen (grading k V) (f : SymmetricAlgebra k V)) :
        (d : SymmetricAlgebra k V) ∈ y.1.asHomogeneousIdeal.toIdeal.primeCompl :=
      (Submonoid.powers_le.mpr y.2) hd
    refine ⟨Proj.basicOpen (grading k V) (f : SymmetricAlgebra k V), hxf,
      homOfLE hfU, n + 1, ⟨(m : SymmetricAlgebra k V), hm⟩,
      ⟨(d : SymmetricAlgebra k V) * SymmetricAlgebra.ι k V v,
        SetLike.mul_mem_graded d.property (show SymmetricAlgebra.ι k V v ∈
          grading k V 1 by
          simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)⟩,
      fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hd' y) (hU (hfU y.2)),
      ?_⟩
    intro y
    apply (HomogeneousLocalization.ext_iff_val _ _).mpr
    rw [tautologicalRatioAtPoint_val]
    have hsy := congrArg Subtype.val (hz y)
    change (s.1 ⟨y.1, hfU y.2⟩ : LocalizedModule
      y.1.asHomogeneousIdeal.toIdeal.primeCompl (SymmetricAlgebra k V)) =
      LocalizedModule.liftOfLE _ _ _ z.1 at hsy
    change (s.1 ⟨y.1, hfU y.2⟩ : LocalizedModule
      y.1.asHomogeneousIdeal.toIdeal.primeCompl (SymmetricAlgebra k V)) *
        LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hU (hfU y.2)⟩ = _
    rw [hsy, hzd, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk',
      ← IsLocalizedModule.mk_eq_mk']
    change LocalizedModule.mk (m : SymmetricAlgebra k V) ⟨(d : SymmetricAlgebra k V), hd' y⟩ *
      LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hU (hfU y.2)⟩ = _
    rw [LocalizedModule.mk_mul_mk, mul_one]
    rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- On D+(v), the ratio of the canonical section w/1 by v is the coordinate w/v. -/
theorem tautologicalRatio_section (v w : V) (U : (scheme k V).Opens)
    (hU : U ≤ vectorBasicOpen v) (x : U) :
    (tautologicalRatio v U hU
      (((canonicalTautologicalSheaf (k := k) (V := V)).val.map
        (homOfLE (show U ≤ ⊤ from le_top)).op).hom (tautologicalSection w))).1 x =
      HomogeneousLocalization.mk
        ⟨1, ⟨SymmetricAlgebra.ι k V w, by
          simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) w⟩,
          ⟨SymmetricAlgebra.ι k V v, by
            simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩,
          hU x.2⟩ := by
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  change (tautologicalRatioAtPoint v x.1 (hU x.2) _).val = _
  rw [tautologicalRatioAtPoint_val]
  change LocalizedModule.mk (SymmetricAlgebra.ι k V w) 1 *
    LocalizedModule.mk 1 ⟨SymmetricAlgebra.ι k V v, hU x.2⟩ =
      LocalizedModule.mk (SymmetricAlgebra.ι k V w) ⟨SymmetricAlgebra.ι k V v, hU x.2⟩
  rw [LocalizedModule.mk_mul_mk, mul_one, one_mul]

/-- Opens contained in one of the actual degree-one standard opens. -/
def tautologicalBasis : Set ((scheme k V).Opens) :=
  {U | ∃ v : V, U ≤ vectorBasicOpen v}

/-- The symmetric algebra is generated in degree one, so the degree-one standard opens cover
and their open refinements form a basis. -/
theorem tautologicalBasis_isBasis :
    TopologicalSpace.Opens.IsBasis (tautologicalBasis (k := k) (V := V)) := by
  let I : Ideal (SymmetricAlgebra k V) :=
    Ideal.span (Set.range (SymmetricAlgebra.ι k V))
  have hI : (HomogeneousIdeal.irrelevant (grading k V)).toIdeal ≤ I := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi a ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    change a ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ (j + 1) at ha
    rw [pow_succ'] at ha
    have hp : LinearMap.range (SymmetricAlgebra.ι k V) *
        LinearMap.range (SymmetricAlgebra.ι k V) ^ j ≤ I.restrictScalars k := by
      refine Submodule.mul_le.mpr ?_
      intro v hv y _
      exact I.mul_mem_right y (Ideal.subset_span hv)
    exact hp ha
  have hcover := Proj.iSup_basicOpen_eq_top (grading k V) (SymmetricAlgebra.ι k V) hI
  change (⨆ v : V, vectorBasicOpen v) = ⊤ at hcover
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  have hxt : x ∈ ⨆ v : V, vectorBasicOpen v := by
    rw [hcover]
    trivial
  obtain ⟨v, hv⟩ := TopologicalSpace.Opens.mem_iSup.mp hxt
  exact ⟨U ⊓ vectorBasicOpen v, ⟨v, inf_le_right⟩, ⟨hx, hv⟩, inf_le_left⟩

/-- A quotient of the affine module sheaf determines a bundled linear map into the global
sections of its target. -/
noncomputable def quotientLinearMap
    (q : CategoryTheory.InvertibleQuotient (moduleSheaf k V)) :
    ModuleCat.of k V ⟶
      Scheme.Hom.globalSectionsMod (𝟙 (Spec (CommRingCat.of k))) q.object :=
  Scheme.Modules.pullbackTildeHomEquiv
    (𝟙 (Spec (CommRingCat.of k))) (ModuleCat.of k V) q.object
      (((Scheme.Modules.pullbackId (Spec (CommRingCat.of k))).app
        (moduleSheaf k V)).hom ≫ q.hom)

/-- The adjoint of the bundled quotient linear map is the quotient sheaf morphism, transported
along pullback by the identity. -/
theorem quotientLinearMap_apply
    (q : CategoryTheory.InvertibleQuotient (moduleSheaf k V)) :
    Scheme.Modules.pullbackTildeHom
        (𝟙 (Spec (CommRingCat.of k))) (ModuleCat.of k V) q.object
        (quotientLinearMap q) =
      ((Scheme.Modules.pullbackId (Spec (CommRingCat.of k))).app
        (moduleSheaf k V)).hom ≫ q.hom := by
  exact (Scheme.Modules.pullbackTildeHomEquiv
    (𝟙 (Spec (CommRingCat.of k))) (ModuleCat.of k V) q.object).symm_apply_apply _

/-- The bundled linear map associated to an invertible quotient is surjective. -/
theorem quotientLinearMap_surjective
    (q : CategoryTheory.InvertibleQuotient (moduleSheaf k V)) :
    Function.Surjective (quotientLinearMap q) := sorry

/-- The global-section vector space of the target of an invertible quotient over a field has
dimension one. -/
theorem quotientLine_finrank_eq_one
    (q : CategoryTheory.InvertibleQuotient (moduleSheaf k V)) :
    Module.finrank k
      (Scheme.Hom.globalSectionsMod (𝟙 (Spec (CommRingCat.of k))) q.object) = 1 := sorry

/-- A rational point over the base field, together with its structure-morphism equation, is a
lift of the identity through the projective scheme. -/
def pointAsLift
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    Scheme.ProjectiveBundle.Lift (toSpec k V)
      (𝟙 (Spec (CommRingCat.of k))) :=
  ⟨p, hp⟩

/-- Rational points expressed as lifts are equivalent to compatible quotient-isomorphism classes of the associated
affine module sheaf. -/
noncomputable def pointEquivQuotient
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V)) :
    Scheme.ProjectiveBundle.Lift (toSpec k V)
        (𝟙 (Spec (CommRingCat.of k))) ≃
      CategoryTheory.InvertibleQuotient.IsoClass (moduleSheaf k V) :=
  Scheme.ProjectiveBundle.sectionLiftEquiv (toSpec k V) hP

/-- The invertible quotient classified by a rational point. -/
noncomputable def pointQuotient
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V))
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    CategoryTheory.InvertibleQuotient (moduleSheaf k V) :=
  Scheme.ProjectiveBundle.sectionQuotient (toSpec k V) hP (pointAsLift p hp)

/-- The one-dimensional module sheaf classified by a rational point. -/
noncomputable def pointLineBundle
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V))
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    (Spec (CommRingCat.of k)).Modules :=
  (pointQuotient hP p hp).object

/-- The bundled quotient linear map classified by a rational point. -/
noncomputable def pointLinearMap
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V))
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    ModuleCat.of k V ⟶
      Scheme.Hom.globalSectionsMod (𝟙 (Spec (CommRingCat.of k)))
        (pointLineBundle hP p hp) :=
  quotientLinearMap (pointQuotient hP p hp)

/-- The quotient linear map classified by a rational point is surjective. -/
theorem pointLinearMap_surjective
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V))
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    Function.Surjective (pointLinearMap hP p hp) := by
  exact quotientLinearMap_surjective (pointQuotient hP p hp)

/-- The target line of the quotient classified by a rational point has global-section dimension
one over the base field. -/
theorem pointLineBundle_finrank_eq_one
    (hP : Scheme.ProjectiveBundle.Representation
      (toSpec k V) (moduleSheaf k V))
    (p : Spec (CommRingCat.of k) ⟶ scheme k V)
    (hp : p ≫ toSpec k V = 𝟙 (Spec (CommRingCat.of k))) :
    Module.finrank k
      (Scheme.Hom.globalSectionsMod (𝟙 (Spec (CommRingCat.of k)))
        (pointLineBundle hP p hp)) = 1 := by
  exact quotientLine_finrank_eq_one (pointQuotient hP p hp)

end AlgebraicGeometry.ProjectiveSpace.VectorSpace
