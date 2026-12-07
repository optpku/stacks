module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
public import Mathlib.FieldTheory.Minpoly.Field
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct

/-!
# Forward stalk comparison for the compact-support presheaf

The canonical maps identifying the presheaf fibre of `f_{p!} F` at a geometric
point `ȳ` with the coproduct of the sheaf fibres of `F` at geometric points of
`X` over `ȳ`.
-/

@[expose] public section

open CategoryTheory hiding Over
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [fQuasiFinite : LocallyQuasiFinite f]
  [fLocallyFiniteType : LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

/-- The source projection of the small étale base change is the second pullback projection. -/
theorem baseChangeToSource_eq_snd (V : Y.Etale) :
    baseChangeToSource f V = pullback.snd V.hom f := rfl

/-- The pairing lift of a geometric point of `X` over `ȳ` with a lift of `ȳ` to
an étale `Y`-scheme, as a morphism to `X_V`. -/
def pairingSchemeHom {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (x : Fiber f ybar) :
    Spec (.of ybar.K) ⟶ baseChangeScheme f V :=
  pullback.lift v.left x.lift ((CategoryTheory.Over.w v).trans x.fac.symm)

/-- The pairing lift of a geometric point of `X` over `ȳ` with a lift of `ȳ` to
an étale `Y`-scheme, as a point of `X_V`. -/
def pairingPoint {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (x : Fiber f ybar) : baseChangeScheme f V :=
  pairingSchemeHom f ybar v x (default : Spec (.of ybar.K))

/-- The point recorded by `SpecToEquivOfField` is the image of the unique point
of `Spec K`. -/
theorem specToEquivOfField_fst_eq_apply {K : Type u} [Field K] {S : Scheme.{u}}
    (g : Spec (.of K) ⟶ S) :
    (SpecToEquivOfField K S g).1 = g default :=
  (Eq.trans
      (Scheme.fromSpecResidueField_apply (SpecToEquivOfField K S g).1
        (Spec.map (SpecToEquivOfField K S g).2 default)).symm
      (Scheme.Hom.comp_apply (Spec.map (SpecToEquivOfField K S g).2)
        (S.fromSpecResidueField (SpecToEquivOfField K S g).1) default).symm).trans
    (congrArg (fun h : Spec (.of K) ⟶ S ↦ h default)
      ((SpecToEquivOfField K S).left_inv g))

/-- Algebra structure on the field of `ȳ` over `κ(v)`, transported along the
fibre equality of a support point. -/
@[reducible]
def supportBaseAlgebra {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K))) :
    Algebra (V.left.residueField ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z)) ybar.K :=
  ((V.left.residueFieldCongr
        (hz.trans (specToEquivOfField_fst_eq_apply v.left).symm)).hom ≫
      (SpecToEquivOfField ybar.K V.left v.left).2).hom.toAlgebra

/-- Algebra maps `κ(z) →ₐ[κ(v)] ȳ.K` at a fibre point of an admissible support. -/
abbrev supportResidueAlgHom {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K))) :
    Type u :=
  @AlgHom
    (V.left.residueField ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z))
    ((LocallyClosedReduction.scheme A.subset).residueField z)
    ybar.K _ _ _
    (Scheme.Hom.residueFieldAlgebra ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V)) z)
    (supportBaseAlgebra f ybar v A z hz)

/-- There are only finitely many `κ(v)`-algebra maps from `κ(z)` into `ȳ.K`. -/
theorem finite_supportResidueAlgHom {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K))) :
    Finite (supportResidueAlgHom f ybar v A z hz) :=
  @Finite.of_fintype _ <|
    @minpoly.AlgHom.fintype
      (V.left.residueField ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z))
      ((LocallyClosedReduction.scheme A.subset).residueField z) ybar.K
      _ _ _ _ (Scheme.Hom.residueFieldAlgebra _ z)
      (supportBaseAlgebra f ybar v A z hz)
      (Scheme.Hom.QuasiFiniteAt.moduleFinite_residueField
        (@Scheme.Hom.quasiFiniteAt _ _ _
          (@AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _ _ _ A.toBase_isFinite) z))

/-- The finite set of `κ(v)`-algebra maps from `κ(z)` into `ȳ.K`. -/
def supportResidueAlgHomFinset {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K))) :
    Finset (supportResidueAlgHom f ybar v A z hz) :=
  (Set.finite_univ_iff.mpr (finite_supportResidueAlgHom f ybar v A z hz)).toFinset

/-- The underlying ring homomorphism of a fibrewise residue-field algebra map. -/
def supportResidueRingHom {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K)))
    (φ : supportResidueAlgHom f ybar v A z hz) :
    (LocallyClosedReduction.scheme A.subset).residueField z →+* ybar.K :=
  @AlgHom.toRingHom
    (V.left.residueField ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z))
    ((LocallyClosedReduction.scheme A.subset).residueField z)
    ybar.K _ _ _
    (Scheme.Hom.residueFieldAlgebra ((LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V)) z)
    (supportBaseAlgebra f ybar v A z hz) φ

/-- The `CommRingCat` morphism associated to a fibrewise residue-field algebra
map. -/
def supportResidueCommRingHom {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K)))
    (φ : supportResidueAlgHom f ybar v A z hz) :
    (LocallyClosedReduction.scheme A.subset).residueField z ⟶ .of ybar.K :=
  CommRingCat.ofHom (supportResidueRingHom f ybar v A z hz φ)

set_option backward.isDefEq.respectTransparency false in
/-- The residue-field algebra condition is precisely the commuting triangle over `v̄`. -/
private theorem supportResidueCommRingHom_comp {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z =
      v.left (default : Spec (.of ybar.K)))
    (φ : supportResidueAlgHom f ybar v A z hz) :
    (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V).residueFieldMap z ≫
        supportResidueCommRingHom f ybar v A z hz φ =
      (V.left.residueFieldCongr
        (hz.trans (specToEquivOfField_fst_eq_apply v.left).symm)).hom ≫
        (SpecToEquivOfField ybar.K V.left v.left).2 := by
  letI := Scheme.Hom.residueFieldAlgebra
    (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z
  letI := supportBaseAlgebra f ybar v A z hz
  ext a
  exact φ.commutes a

set_option backward.isDefEq.respectTransparency false in
/-- A residue-field algebra map gives the original geometric lift on the base. -/
theorem supportPointToBase {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z =
      v.left (default : Spec (.of ybar.K)))
    (φ : supportResidueAlgHom f ybar v A z hz) :
    Spec.map (supportResidueCommRingHom f ybar v A z hz φ) ≫
        (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z ≫
        LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V = v.left := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
      (f := LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V),
    ← Spec.map_comp_assoc, supportResidueCommRingHom_comp]
  simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
  exact (SpecToEquivOfField ybar.K V.left).left_inv v.left

set_option backward.isDefEq.respectTransparency false in
/-- The geometric point of `X` over `ȳ` associated to a `κ(v)`-algebra map from
the residue field of a fibre point of an admissible support. -/
def overOfSupportPoint {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z = v.left (default : Spec (.of ybar.K)))
    (φ : supportResidueAlgHom f ybar v A z hz) :
    Fiber f ybar :=
  Fiber.of
    (Spec.map (supportResidueCommRingHom f ybar v A z hz φ) ≫
        (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z ≫
          LocallyClosedReduction.ι A.subset ≫ baseChangeToSource f V)
    (by
      have hb := congrArg (fun k : Spec (.of ybar.K) ⟶ V.left ↦ k ≫ V.hom)
        (supportPointToBase f ybar v A z hz φ)
      have hv : v.left ≫ V.hom = ybar.hom := CategoryTheory.Over.w v
      simpa only [Category.assoc, baseChangeToSource_eq_snd, baseChangeToBase,
        pullback.condition] using hb.trans hv)

/-- The finite set of geometric points of `X` over `ȳ` lying on an admissible
support in the fibre of a lift of `ȳ`, obtained by taking every `κ(v)`-algebra
map from the residue field of each scheme point of the fibre. -/
def supportOverFinset {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V) : Finset (Fiber f ybar) :=
  let y0 := v.left (default : Spec (.of ybar.K))
  let g := LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V
  let hfin := @Scheme.Hom.finite_preimage_singleton _ _ g
    (@AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _ _ g A.toBase_isFinite)
    (@AlgebraicGeometry.instQuasiCompactOfIsAffineHom _ _ g A.toBase_isFinite.toIsAffineHom) y0
  @Finset.biUnion _ _ (Classical.decEq _) hfin.toFinset.attach fun z ↦
    let hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z.1 = y0 :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin.mem_toFinset.mp z.2))
    @Finset.image _ _ (Classical.decEq _) (fun ψ ↦
      overOfSupportPoint f ybar v A z.1 hz ψ)
      (supportResidueAlgHomFinset f ybar v A z.1 hz)

/-- The finite enumeration contains exactly the residue-field lifts used to build it. -/
private theorem mem_supportOverFinset {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar) :
    x ∈ supportOverFinset f ybar v A ↔
      ∃ (z : LocallyClosedReduction.scheme A.subset)
        (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z =
          v.left (default : Spec (.of ybar.K)))
        (φ : supportResidueAlgHom f ybar v A z hz),
        overOfSupportPoint f ybar v A z hz φ = x := by
  classical
  simp only [supportOverFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨z, φ, _, hφ⟩
    exact ⟨z.1, _, φ, hφ⟩
  · rintro ⟨z, hz, φ, hφ⟩
    refine ⟨⟨z, ?_⟩, φ, ?_, hφ⟩
    · simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] using hz
    · simp [supportResidueAlgHomFinset]

set_option backward.isDefEq.respectTransparency false in
/-- Geometric points in `supportOverFinset` are those whose pairing with `v̄`
lies on the admissible support. -/
theorem mem_supportOverFinset_iff {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar) :
    x ∈ supportOverFinset f ybar v A ↔
      pairingPoint f ybar v x ∈ (A.subset : Set (baseChangeScheme f V)) := by
  rw [mem_supportOverFinset]
  constructor
  · rintro ⟨z, hz, φ, rfl⟩
    have hpair : pairingSchemeHom f ybar v (overOfSupportPoint f ybar v A z hz φ) =
        Spec.map (supportResidueCommRingHom f ybar v A z hz φ) ≫
          (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z ≫
          LocallyClosedReduction.ι A.subset := by
      apply pullback.hom_ext
      · simpa only [pairingSchemeHom, pullback.lift_fst, baseChangeToBase, Category.assoc] using
          (supportPointToBase f ybar v A z hz φ).symm
      · simp only [pairingSchemeHom, pullback.lift_snd, overOfSupportPoint, Fiber.of, Category.assoc,
          baseChangeToSource_eq_snd, LocallyClosedReduction.ι]
    change pairingSchemeHom f ybar v (overOfSupportPoint f ybar v A z hz φ)
      (default : Spec (.of ybar.K)) ∈ (A.subset : Set _)
    rw [hpair, ← LocallyClosedReduction.range_ι A.subset]
    exact ⟨_, rfl⟩
  · intro hx
    have hrange : Set.range (pairingSchemeHom f ybar v x) ⊆ (A.subset : Set _) := by
      rintro _ ⟨t, rfl⟩
      have ht : t = (default : Spec (.of ybar.K)) := Subsingleton.elim _ _
      simpa only [ht, pairingPoint] using hx
    let m := LocallyClosedReduction.lift A.subset (pairingSchemeHom f ybar v x) hrange
    let η := SpecToEquivOfField ybar.K (LocallyClosedReduction.scheme A.subset) m
    let z := η.1
    let ψ := η.2
    let g := LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V
    have hm : Spec.map ψ ≫ (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z = m :=
      (SpecToEquivOfField ybar.K (LocallyClosedReduction.scheme A.subset)).left_inv m
    have hb : (Spec.map ψ ≫
          (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z) ≫ g = v.left := by
      rw [hm]
      dsimp only [m, g]
      rw [← Category.assoc, LocallyClosedReduction.lift_ι]
      exact pullback.lift_fst _ _ _
    have heq : (⟨g z, g.residueFieldMap z ≫ ψ⟩ :
        Σ t : V.left, V.left.residueField t ⟶ .of ybar.K) =
        SpecToEquivOfField ybar.K V.left v.left := by
      apply (SpecToEquivOfField ybar.K V.left).symm.injective
      rw [Equiv.symm_apply_apply]
      change Spec.map (g.residueFieldMap z ≫ ψ) ≫
        V.left.fromSpecResidueField (g z) = v.left
      simpa only [Spec.map_comp, Category.assoc,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] using hb
    obtain ⟨e, he⟩ := SpecToEquivOfField_eq_iff.mp heq
    let hz : g z = v.left (default : Spec (.of ybar.K)) :=
      e.trans (specToEquivOfField_fst_eq_apply v.left)
    letI := Scheme.Hom.residueFieldAlgebra g z
    letI := supportBaseAlgebra f ybar v A z hz
    let φ : supportResidueAlgHom f ybar v A z hz :=
      { toRingHom := ψ.hom
        commutes' := fun a ↦ congrArg (fun k ↦ k.hom a) he }
    refine ⟨z, hz, φ, ?_⟩
    apply Fiber.ext
    change (Spec.map ψ ≫
      (LocallyClosedReduction.scheme A.subset).fromSpecResidueField z ≫
      LocallyClosedReduction.ι A.subset ≫ baseChangeToSource f V) = x.lift
    rw [← Category.assoc, ← Category.assoc, hm]
    dsimp only [m]
    rw [LocallyClosedReduction.lift_ι]
    exact pullback.lift_snd _ _ _

/-- Membership in `supportOverFinset` implies that the pairing lands in the
ambient open of the admissible support. -/
theorem supportOverFinset_mem_ambient {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    {x : Fiber f ybar} (hx : x ∈ supportOverFinset f ybar v A) :
    pairingPoint f ybar v x ∈ (A.ambient : Set _) :=
  A.subset_le_ambient ((mem_supportOverFinset_iff f ybar v A x).mp hx)

/-- The étale `X`-scheme underlying the ambient open of an admissible support. -/
def ambientEtale {V : Y.Etale} (A : Admissible f V) : X.Etale :=
  Etale.mk (Scheme.Opens.ι A.ambient ≫ baseChangeToSource f V)

set_option backward.isDefEq.respectTransparency false in
/-- The pairing morphism of a geometric point in the ambient open factors through
that open immersion. -/
theorem pairingSchemeHom_range_subset_ambient {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar)
    (hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)) :
    Set.range (pairingSchemeHom f ybar v x) ⊆ Set.range A.ambient.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  have hz : z = (default : Spec (.of ybar.K)) := Subsingleton.elim _ _
  simpa only [hz, pairingPoint] using hx

/-- Open-immersion lift of a pairing into the ambient open of an admissible
support. -/
def ambientOpenLift {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V) (x : Fiber f ybar)
    (hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)) :
    Spec (.of ybar.K) ⟶ A.ambient.toScheme :=
  (A.ambient.instIsOpenImmersionι).lift A.ambient.ι
    (pairingSchemeHom f ybar v x)
    (pairingSchemeHom_range_subset_ambient f ybar v A x hx)

/-- The lift of a geometric point of `X` over `ȳ` to the ambient open of an
admissible support, when the pairing lands in that open. -/
def ambientFiberLift {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V) (x : Fiber f ybar)
    (hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)) :
    (toSmallEtalePoint x.point).fiber.obj (ambientEtale f A) :=
  CategoryTheory.Over.homMk (ambientOpenLift f ybar v A x hx) (by
    change ambientOpenLift f ybar v A x hx ≫
      (A.ambient.ι ≫ baseChangeToSource f V) = x.lift
    rw [← Category.assoc, ambientOpenLift, IsOpenImmersion.lift_fac]
    exact pullback.lift_snd _ _ _)

/-- Germ of an ambient supported section at a geometric point of `X` over `ȳ`. -/
def supportGerm (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar)
    (hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)) :
    sections f F A ⟶
      (toSmallEtalePoint x.point).sheafFiber.obj F :=
  AddCommGrpCat.ofHom
    { toFun := fun σ ↦
        (toSmallEtalePoint x.point).toPresheafFiber
          (ambientEtale f A) (ambientFiberLift f ybar v A x hx) F.1 σ.1
      map_zero' := map_zero _
      map_add' := fun σ τ ↦ map_add _ σ.1 τ.1 }

set_option backward.isDefEq.respectTransparency false in
/-- The map sending a supported section on `X_V` to the finite sum of its germs
at geometric points of the support over `ȳ`. -/
@[no_expose]
def supportToCoproduct (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : Admissible f V) :
    sections f F A ⟶ (abelianStalkCoproduct f ybar).obj F :=
  AddCommGrpCat.ofHom
    { toFun := fun σ ↦
        ∑ x ∈ (supportOverFinset f ybar v A).attach,
          (Sigma.ι (fun x : Fiber f ybar ↦
              (toSmallEtalePoint x.point).sheafFiber.obj F) x.1)
            (supportGerm f ybar F v A x.1
              (supportOverFinset_mem_ambient f ybar v A x.2) σ)
      map_zero' := by
        apply Finset.sum_eq_zero
        intro x hx
        exact map_zero (((Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1).hom).comp
            (supportGerm f ybar F v A x.1
              (supportOverFinset_mem_ambient f ybar v A x.2)).hom)
      map_add' := by
        intro σ τ
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        exact map_add (((Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1).hom).comp
            (supportGerm f ybar F v A x.1
              (supportOverFinset_mem_ambient f ybar v A x.2)).hom) σ τ }


/-- Geometric points of an admissible support over a pointed neighbourhood.
This finite set depends on the support, not on a chosen section. -/
def supportGermPoints {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) :
    Finset (Fiber f ybar) := supportOverFinset f ybar v A

/-- The étale ambient open of an admissible support. -/
def supportGermEtale {V : Y.Etale} (A : Admissible f V) : X.Etale :=
  Etale.mk (Scheme.Opens.ι A.ambient ≫ baseChangeToSource f V)

/-- The pointed ambient neighbourhood used to take each supported germ. -/
@[no_expose]
def supportGermLift {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : {x // x ∈ supportGermPoints f ybar v A}) :
    (toSmallEtalePoint x.1.point).fiber.obj (supportGermEtale f A) :=
  ambientFiberLift f ybar v A x.1 (supportOverFinset_mem_ambient f ybar v A x.2)

/-- The fixed supported-germ lift lies over the original pointed base
neighbourhood. This exposes the base component of the pairing construction. -/
theorem supportGermLift_toBase {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : {x // x ∈ supportGermPoints f ybar v A}) :
    (supportGermLift f ybar v A x).left ≫ A.ambient.ι ≫
      baseChangeToBase f V = v.left := by
  change ambientOpenLift f ybar v A x.1
    (supportOverFinset_mem_ambient f ybar v A x.2) ≫ A.ambient.ι ≫
    baseChangeToBase f V = v.left
  rw [← Category.assoc, ambientOpenLift, IsOpenImmersion.lift_fac]
  exact pullback.lift_fst _ _ _

/-- Pair a lift of the base point with a same-field lift in `X`. -/
def supportBaseLift {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (x : Fiber f ybar) :
    (toSmallEtalePoint x.point).fiber.obj ((smallEtalePullback f).obj V) :=
  CategoryTheory.Over.homMk
    (pullback.lift v.left x.lift ((CategoryTheory.Over.w v).trans x.fac.symm))
    (pullback.lift_snd _ _ _)

/-- Membership in the finite support fibre is membership of the paired point
in the specified admissible subset. -/
theorem mem_supportGermPoints_iff {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) (x : Fiber f ybar) :
    x ∈ supportGermPoints f ybar v A ↔
      (supportBaseLift f ybar v x).left (default : Spec (.of ybar.K)) ∈ (A.subset : Set (baseChangeScheme f V)) :=
  mem_supportOverFinset_iff f ybar v A x

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the ambient open in a supported germ gives the paired lift. -/
theorem supportGermLift_map_inclusion {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : {x // x ∈ supportGermPoints f ybar v A}) :
    (toSmallEtalePoint x.val.point).fiber.map
      (MorphismProperty.Over.homMk A.ambient.ι rfl :
        supportGermEtale f A ⟶ (smallEtalePullback f).obj V)
      (supportGermLift f ybar v A x) = supportBaseLift f ybar v x.val := by
  apply CategoryTheory.Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

private theorem supportToCoproduct_sum_germs_aux
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (σ : sections f F A) :
    supportToCoproduct f ybar F v A σ =
      ∑ x ∈ (supportGermPoints f ybar v A).attach,
        (Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1)
          ((toSmallEtalePoint x.1.point).toPresheafFiber
            (supportGermEtale f A) (supportGermLift f ybar v A x) F.1 σ.1) := rfl


/-- The supported-section comparison is the finite sum of the actual ambient
section germs. This formula also applies to sections with module coefficients
by forgetting their scalar action. -/
theorem supportToCoproduct_sum_germs
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (σ : sections f F A) :
    supportToCoproduct f ybar F v A σ =
      ∑ x ∈ (supportGermPoints f ybar v A).attach,
        (Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1)
          ((toSmallEtalePoint x.1.point).toPresheafFiber
            (supportGermEtale f A) (supportGermLift f ybar v A x) F.1 σ.1) := by
  exact supportToCoproduct_sum_germs_aux f ybar F v A σ

set_option backward.isDefEq.respectTransparency false in
/-- A point of the largest vanishing open has zero germ. -/
theorem pointGerm_eq_zero_of_mem_largestVanishingOpen
    (sbar : GeometricPoint X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.Etale) (u : (toSmallEtalePoint sbar).fiber.obj U) (σ : F.1.obj (op U))
    (hx : u.left (default : Spec (.of sbar.K)) ∈ largestVanishingOpen F U σ) :
    (toSmallEtalePoint sbar).toPresheafFiber U u F.1 σ = 0 := by
  let W := largestVanishingOpen F U σ
  let V : X.Etale := Etale.mk (W.ι ≫ U.hom)
  let j : V ⟶ U := MorphismProperty.Over.homMk W.ι
  let l : Spec (.of sbar.K) ⟶ W.toScheme := IsOpenImmersion.lift W.ι u.left (by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    rw [Subsingleton.elim a (default : Spec (.of sbar.K))]
    exact hx)
  have hl : l ≫ W.ι = u.left := IsOpenImmersion.lift_fac _ _ _
  let u' : (toSmallEtalePoint sbar).fiber.obj V := CategoryTheory.Over.homMk l (by
    change l ≫ (W.ι ≫ U.hom) = sbar.hom
    rw [← Category.assoc, hl]
    exact CategoryTheory.Over.w u)
  have hu : (toSmallEtalePoint sbar).fiber.map j u' = u := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact hl
  have hw := (toSmallEtalePoint sbar).toPresheafFiber_w_apply j u' F.1 σ
  rw [hu] at hw
  have hz : F.1.map j.op σ = 0 := largestVanishingOpen_spec F U σ
  rw [hz] at hw
  exact hw.symm.trans (map_zero
    ((toSmallEtalePoint sbar).toPresheafFiber V u' F.1).hom)

set_option backward.isDefEq.respectTransparency false in
/-- A supported section has zero germ at a pairing outside its support. -/
private theorem supportGerm_eq_zero_of_not_mem_support
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar) (hxA : pairingPoint f ybar v x ∈ (A.ambient : Set _))
    (hx : pairingPoint f ybar v x ∉ (A.subset : Set _)) (σ : sections f F A) :
    supportGerm f ybar F v A x hxA σ = 0 := by
  let U := ambientEtale f A
  let u := ambientFiberLift f ybar v A x hxA
  have hs := (mem_sections f F A σ.val).mp σ.property
  have hi : A.ambient.ι (u.left (default : Spec (.of ybar.K))) =
      pairingPoint f ybar v x := by
    change A.ambient.ι (ambientOpenLift f ybar v A x hxA default) =
      pairingSchemeHom f ybar v x default
    exact (Scheme.Hom.comp_apply (ambientOpenLift f ybar v A x hxA)
      A.ambient.ι default).symm.trans
        (congrArg (fun k : Spec (.of ybar.K) ⟶ baseChangeScheme f V ↦ k default)
          (show ambientOpenLift f ybar v A x hxA ≫ A.ambient.ι =
            pairingSchemeHom f ybar v x from IsOpenImmersion.lift_fac _ _ _))
  have hn : u.left (default : Spec (.of ybar.K)) ∉ abelianSheafSectionSupport F U σ.val := by
    intro hp
    exact hx (hi ▸ hs ⟨u.left (default : Spec (.of ybar.K)), hp, rfl⟩)
  have hW : u.left (default : Spec (.of ybar.K)) ∈ largestVanishingOpen F U σ.val := by
    change ¬ u.left (default : Spec (.of ybar.K)) ∉ largestVanishingOpen F U σ.val at hn
    exact not_not.mp hn
  exact pointGerm_eq_zero_of_mem_largestVanishingOpen x.point F U u σ.val hW

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the ambient open preserves germs at the common geometric lift. -/
theorem supportGerm_sectionsMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) {A B : Admissible f V} (h : A ≤ B)
    (x : Fiber f ybar) (hxB : pairingPoint f ybar v x ∈ (B.ambient : Set _))
    (σ : sections f F A) :
    supportGerm f ybar F v B x hxB (sectionsMap f F h σ) =
      supportGerm f ybar F v A x ((show B.ambient ≤ A.ambient from h.2) hxB) σ := by
  let ψ := FiniteSupportColimit.ambientHom f
    (A := AdmissiblePresentation.toIndex f A) (B := AdmissiblePresentation.toIndex f B) h
  have hh : B.ambient ≤ A.ambient := h.2
  have hu : (toSmallEtalePoint x.point).fiber.map ψ (ambientFiberLift f ybar v B x hxB) =
      ambientFiberLift f ybar v A x (hh hxB) := by
    apply CategoryTheory.Over.OverMorphism.ext
    change ambientOpenLift f ybar v B x hxB ≫ (baseChangeScheme f V).homOfLE hh =
      ambientOpenLift f ybar v A x (hh hxB)
    apply (cancel_mono A.ambient.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι]
    simp only [ambientOpenLift, IsOpenImmersion.lift_fac]
  have hw := (toSmallEtalePoint x.point).toPresheafFiber_w_apply
    ψ (ambientFiberLift f ybar v B x hxB) F.1 σ.val
  rw [hu] at hw
  change (toSmallEtalePoint x.point).toPresheafFiber _ _ F.1
    (FiniteSupportColimit.sectionsMap f F h σ).val = _
  rw [FiniteSupportColimit.sectionsMap_apply]
  exact hw

set_option backward.isDefEq.respectTransparency false in
/-- Enlargement of admissible supports enlarges their finite geometric fibers. -/
private theorem supportOverFinset_mono {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) {A B : Admissible f V} (h : A ≤ B) :
    supportOverFinset f ybar v A ⊆ supportOverFinset f ybar v B := by
  intro x hx
  have hs := ((Admissible.le_iff f A B).mp h).1
  exact (mem_supportOverFinset_iff f ybar v B x).mpr
    (hs ((mem_supportOverFinset_iff f ybar v A x).mp hx))

/-- Extend the ambient germ map by zero outside the ambient open. -/
def supportGermOrZero (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (x : Fiber f ybar) : sections f F A ⟶ (toSmallEtalePoint x.point).sheafFiber.obj F := by
  classical
  exact if hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)
    then supportGerm f ybar F v A x hx else 0

/-- The total germ agrees with the ambient germ on the ambient open. -/
theorem supportGermOrZero_apply_of_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) (x : Fiber f ybar)
    (hx : pairingPoint f ybar v x ∈ (A.ambient : Set _)) (σ : sections f F A) :
    supportGermOrZero f ybar F v A x σ = supportGerm f ybar F v A x hx σ := by
  classical
  simp only [supportGermOrZero, dif_pos hx]

/-- The total germ of a supported section vanishes off its finite support fiber. -/
private theorem supportGermOrZero_apply_eq_zero
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) (x : Fiber f ybar)
    (hx : x ∉ supportOverFinset f ybar v A) (σ : sections f F A) :
    supportGermOrZero f ybar F v A x σ = 0 := by
  classical
  by_cases hA : pairingPoint f ybar v x ∈ (A.ambient : Set _)
  · rw [supportGermOrZero_apply_of_mem f ybar F v A x hA]
    exact supportGerm_eq_zero_of_not_mem_support f ybar F v A x hA
      (fun h ↦ hx ((mem_supportOverFinset_iff f ybar v A x).mpr h)) σ
  · simp only [supportGermOrZero, dif_neg hA]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original attached germ sum equals the sum of the total germ maps. -/
theorem supportToCoproduct_apply_eq_sum
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) (σ : sections f F A) :
    supportToCoproduct f ybar F v A σ = ∑ x ∈ supportOverFinset f ybar v A,
      (Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x)
        (supportGermOrZero f ybar F v A x σ) := by
  classical
  change (∑ x ∈ (supportOverFinset f ybar v A).attach,
    (Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x.1)
      (supportGerm f ybar F v A x.1 (supportOverFinset_mem_ambient f ybar v A x.2) σ)) = _
  rw [← Finset.sum_attach (supportOverFinset f ybar v A) (fun x : Fiber f ybar ↦
    (Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x)
      (supportGermOrZero f ybar F v A x σ))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [supportGermOrZero_apply_of_mem f ybar F v A x.1
    (supportOverFinset_mem_ambient f ybar v A x.2)]

set_option backward.isDefEq.respectTransparency false in
/-- Germ sums respect enlargement of support and restriction of ambient opens. -/
theorem supportToCoproduct_sectionsMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) {A B : Admissible f V} (h : A ≤ B) :
    sectionsMap f F h ≫ supportToCoproduct f ybar F v B =
      supportToCoproduct f ybar F v A := by
  apply ConcreteCategory.hom_ext
  intro σ
  change supportToCoproduct f ybar F v B (sectionsMap f F h σ) =
    supportToCoproduct f ybar F v A σ
  rw [supportToCoproduct_apply_eq_sum, supportToCoproduct_apply_eq_sum]
  calc
    _ = ∑ x ∈ supportOverFinset f ybar v B,
        (Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x)
          (supportGermOrZero f ybar F v A x σ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hB := supportOverFinset_mem_ambient f ybar v B hx
      have hA := (show B.ambient ≤ A.ambient from h.2) hB
      rw [supportGermOrZero_apply_of_mem f ybar F v B x hB,
        supportGermOrZero_apply_of_mem f ybar F v A x hA,
        supportGerm_sectionsMap f ybar F v h x hB]
    _ = _ := (Finset.sum_subset (supportOverFinset_mono f ybar v h) (by
      intro x hxB hxA
      rw [supportGermOrZero_apply_eq_zero f ybar F v A x hxA]
      exact map_zero (Sigma.ι
        (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x).hom)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The pairing morphism commutes with change of the etale base neighborhood. -/
theorem pairingSchemeHom_baseChange {V W : Y.Etale} (g : V ⟶ W)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (x : Fiber f ybar) :
    pairingSchemeHom f ybar v x ≫ baseChangeSchemeMap f g =
      pairingSchemeHom f ybar ((toSmallEtalePoint ybar).fiber.map g v) x := by
  apply pullback.hom_ext
  · simp only [baseChangeSchemeMap, smallEtalePullback,
      MorphismProperty.Over.pullback_map_left, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, pairingSchemeHom]
    rfl
  · simp only [baseChangeSchemeMap, smallEtalePullback,
      MorphismProperty.Over.pullback_map_left, Category.assoc,
      pullback.lift_snd, pairingSchemeHom]

set_option backward.isDefEq.respectTransparency false in
/-- Pairing points commute with change of the etale base neighborhood. -/
theorem pairingPoint_baseChange {V W : Y.Etale} (g : V ⟶ W)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (x : Fiber f ybar) :
    baseChangeSchemeMap f g (pairingPoint f ybar v x) =
      pairingPoint f ybar ((toSmallEtalePoint ybar).fiber.map g v) x :=
  (Scheme.Hom.comp_apply _ _ (default : Spec (.of ybar.K))).symm.trans
    (congrArg (fun k : Spec (.of ybar.K) ⟶ baseChangeScheme f W ↦ k default)
      (pairingSchemeHom_baseChange f ybar g v x))

set_option backward.isDefEq.respectTransparency false in
/-- The finite support fiber is unchanged under a pointed etale restriction. -/
theorem supportOverFinset_pullback {V W : Y.Etale} (g : V ⟶ W)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f W) :
    supportOverFinset f ybar v (Admissible.pullback f g A) =
      supportOverFinset f ybar ((toSmallEtalePoint ybar).fiber.map g v) A := by
  apply Finset.ext
  intro x
  rw [mem_supportOverFinset_iff, mem_supportOverFinset_iff]
  change baseChangeSchemeMap f g (pairingPoint f ybar v x) ∈ (A.subset : Set _) ↔ _
  rw [pairingPoint_baseChange]

set_option backward.isDefEq.respectTransparency false in
/-- Germs of pulled-back supported sections are the original germs. -/
theorem supportGerm_baseChange
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V W : Y.Etale} (g : V ⟶ W)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f W) (x : Fiber f ybar)
    (hV : pairingPoint f ybar v x ∈ ((Admissible.pullback f g A).ambient : Set _))
    (hW : pairingPoint f ybar ((toSmallEtalePoint ybar).fiber.map g v) x ∈
      (A.ambient : Set _)) (σ : sections f F A) :
    supportGerm f ybar F v (Admissible.pullback f g A) x hV ((restriction f F g).app A σ) =
      supportGerm f ybar F ((toSmallEtalePoint ybar).fiber.map g v) A x hW σ := by
  let ψ := preimageHom f g A.ambient
  have hu : (toSmallEtalePoint x.point).fiber.map ψ
      (ambientFiberLift f ybar v (Admissible.pullback f g A) x hV) =
      ambientFiberLift f ybar ((toSmallEtalePoint ybar).fiber.map g v) A x hW := by
    apply CategoryTheory.Over.OverMorphism.ext
    apply (cancel_mono A.ambient.ι).mp
    change (ambientOpenLift f ybar v (Admissible.pullback f g A) x hV ≫
      preimageSchemeHom f g A.ambient) ≫ A.ambient.ι =
        ambientOpenLift f ybar ((toSmallEtalePoint ybar).fiber.map g v) A x hW ≫ A.ambient.ι
    have hp : preimageSchemeHom f g A.ambient ≫ A.ambient.ι =
        (baseChangeSchemeMap f g ⁻¹ᵁ A.ambient).ι ≫ baseChangeSchemeMap f g :=
      IsOpenImmersion.lift_fac _ _ _
    have hiV : ambientOpenLift f ybar v (Admissible.pullback f g A) x hV ≫
        (baseChangeSchemeMap f g ⁻¹ᵁ A.ambient).ι = pairingSchemeHom f ybar v x :=
      IsOpenImmersion.lift_fac _ _ _
    have hiW : ambientOpenLift f ybar ((toSmallEtalePoint ybar).fiber.map g v) A x hW ≫
        A.ambient.ι = pairingSchemeHom f ybar ((toSmallEtalePoint ybar).fiber.map g v) x :=
      IsOpenImmersion.lift_fac _ _ _
    calc
      _ = ambientOpenLift f ybar v (Admissible.pullback f g A) x hV ≫
          ((baseChangeSchemeMap f g ⁻¹ᵁ A.ambient).ι ≫ baseChangeSchemeMap f g) := by
        rw [Category.assoc, hp]
      _ = (ambientOpenLift f ybar v (Admissible.pullback f g A) x hV ≫
          (baseChangeSchemeMap f g ⁻¹ᵁ A.ambient).ι) ≫ baseChangeSchemeMap f g :=
        (Category.assoc _ _ _).symm
      _ = pairingSchemeHom f ybar v x ≫ baseChangeSchemeMap f g :=
        congrArg (fun k ↦ k ≫ baseChangeSchemeMap f g) hiV
      _ = _ := (pairingSchemeHom_baseChange f ybar g v x).trans hiW.symm
  have hw := (toSmallEtalePoint x.point).toPresheafFiber_w_apply ψ
    (ambientFiberLift f ybar v (Admissible.pullback f g A) x hV) F.1 σ.val
  rw [hu] at hw
  change (toSmallEtalePoint x.point).toPresheafFiber _ _ F.1 (F.1.map ψ.op σ.val) = _
  exact hw

set_option backward.isDefEq.respectTransparency false in
/-- Germ sums commute with restriction to a pointed etale base neighborhood. -/
private theorem supportToCoproduct_restriction
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V W : Y.Etale} (g : V ⟶ W)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f W) :
    (restriction f F g).app A ≫ supportToCoproduct f ybar F v (Admissible.pullback f g A) =
      supportToCoproduct f ybar F ((toSmallEtalePoint ybar).fiber.map g v) A := by
  apply ConcreteCategory.hom_ext
  intro σ
  change supportToCoproduct f ybar F v (Admissible.pullback f g A) ((restriction f F g).app A σ) =
    supportToCoproduct f ybar F ((toSmallEtalePoint ybar).fiber.map g v) A σ
  rw [supportToCoproduct_apply_eq_sum, supportToCoproduct_apply_eq_sum,
    supportOverFinset_pullback]
  apply Finset.sum_congr rfl
  intro x hxW
  have hxV : x ∈ supportOverFinset f ybar v (Admissible.pullback f g A) :=
    (supportOverFinset_pullback f ybar g v A).symm ▸ hxW
  have hV := supportOverFinset_mem_ambient f ybar v (Admissible.pullback f g A) hxV
  have hW := supportOverFinset_mem_ambient f ybar ((toSmallEtalePoint ybar).fiber.map g v) A hxW
  rw [supportGermOrZero_apply_of_mem f ybar F v (Admissible.pullback f g A) x hV,
    supportGermOrZero_apply_of_mem f ybar F ((toSmallEtalePoint ybar).fiber.map g v) A x hW,
    supportGerm_baseChange f ybar F g v A x hV hW]
set_option backward.isDefEq.respectTransparency false in
/-- Cocone of germ-sum maps from the finite-support diagram at an étale
neighbourhood of `ȳ`. -/
def supportToCoproductCocone (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V) :
    Cocone (diagram f F V) :=
  Cocone.mk ((abelianStalkCoproduct f ybar).obj F)
    { app := fun A ↦ supportToCoproduct f ybar F v A
      naturality := by
        intro A B h
        change sectionsMap f F (leOfHom h) ≫ supportToCoproduct f ybar F v B =
          supportToCoproduct f ybar F v A ≫ 𝟙 _
        simpa only [Category.comp_id] using
          supportToCoproduct_sectionsMap f ybar F v (leOfHom h) }

/-- The comparison out of `f_{p!} F(V)` obtained by summing germs of supported
sections. -/
def lowerShriekPresheafToCoproduct
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) :
    ((lowerShriekPresheaf f).obj F).obj (op V) ⟶
      (abelianStalkCoproduct f ybar).obj F :=
  colimit.desc (diagram f F V) (supportToCoproductCocone f ybar F v)


set_option backward.isDefEq.respectTransparency false in
/-- Germ-sum comparisons commute with pointed etale restriction. -/
theorem lowerShriekPresheafToCoproduct_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V W : Y.Etale}
    (g : V ⟶ W) (v : (toSmallEtalePoint ybar).fiber.obj V) :
    ((lowerShriekPresheaf f).obj F).map g.op ≫
        lowerShriekPresheafToCoproduct f ybar F v =
      lowerShriekPresheafToCoproduct f ybar F
        ((toSmallEtalePoint ybar).fiber.map g v) := by
  apply colimit.hom_ext
  intro A
  simp only [lowerShriekPresheaf, lowerShriekPresheafToCoproduct, Category.assoc,
    ι_colimMap_assoc, colimit.ι_pre_assoc, colimit.ι_desc]
  exact supportToCoproduct_restriction f ybar F g v A

set_option backward.isDefEq.respectTransparency false in
/-- Finite sums of support germs commute with morphisms of coefficient sheaves. -/
private theorem supportToCoproduct_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) :
    (mapDiagram f φ V).app A ≫ supportToCoproduct f ybar G v A =
      supportToCoproduct f ybar F v A ≫ (abelianStalkCoproduct f ybar).map φ := by
  classical
  apply ConcreteCategory.hom_ext
  intro σ
  change supportToCoproduct f ybar G v A ((mapDiagram f φ V).app A σ) =
    (abelianStalkCoproduct f ybar).map φ (supportToCoproduct f ybar F v A σ)
  rw [supportToCoproduct_apply_eq_sum, supportToCoproduct_apply_eq_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hA := supportOverFinset_mem_ambient f ybar v A hx
  rw [supportGermOrZero_apply_of_mem f ybar G v A x hA,
    supportGermOrZero_apply_of_mem f ybar F v A x hA]
  have hι := congrArg (fun k ↦ k (supportGerm f ybar F v A x hA σ))
    (Sigma.ι_map (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.map φ) x)
  simp only [ConcreteCategory.comp_apply] at hι
  change _ = (Limits.Sigma.map (fun x : Fiber f ybar ↦
    (toSmallEtalePoint x.point).sheafFiber.map φ)) _
  rw [hι]
  congr 1
  exact ((toSmallEtalePoint x.point).toPresheafFiber_naturality_apply
    φ.hom (ambientEtale f A) (ambientFiberLift f ybar v A x hA) σ.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison on sections is natural in the coefficient sheaf. -/
theorem lowerShriekPresheafToCoproduct_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V) :
    ((lowerShriekPresheaf f).map φ).app (op V) ≫
        lowerShriekPresheafToCoproduct f ybar G v =
      lowerShriekPresheafToCoproduct f ybar F v ≫
        (abelianStalkCoproduct f ybar).map φ := by
  apply colimit.hom_ext
  intro A
  simp only [lowerShriekPresheaf, lowerShriekPresheafToCoproduct, Category.assoc,
    ι_colimMap_assoc, colimit.ι_desc_assoc, colimit.ι_desc]
  exact supportToCoproduct_map f ybar φ v A

set_option backward.isDefEq.respectTransparency false in
/-- The canonical forward comparison `(f_{p!} F)_ȳ ⟶ ⊕_{f(x̄)=ȳ} F_x̄`, as a
natural transformation of functors in `F`. -/
def lowerShriekPresheafStalkComparison :
    lowerShriekPresheaf f ⋙ (toSmallEtalePoint ybar).presheafFiber ⟶
      abelianStalkCoproduct f ybar where
  app F :=
    (toSmallEtalePoint ybar).presheafFiberDesc
      (fun V v ↦ lowerShriekPresheafToCoproduct f ybar F v)
      (fun _ _ g v ↦ lowerShriekPresheafToCoproduct_naturality f ybar F g v)
  naturality := by
    intro F G φ
    apply (toSmallEtalePoint ybar).presheafFiber_hom_ext
    intro V v
    change (toSmallEtalePoint ybar).toPresheafFiber V v _ ≫
        ((toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheaf f).map φ) ≫ _) = _
    rw [← Category.assoc, toPresheafFiber_naturality, Category.assoc]
    simp only [toPresheafFiber_presheafFiberDesc,
      toPresheafFiber_presheafFiberDesc_assoc]
    exact lowerShriekPresheafToCoproduct_map f ybar φ v

/-- Evaluating the forward comparison at an abelian étale sheaf. -/
theorem lowerShriekPresheafStalkComparison_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriekPresheafStalkComparison f ybar).app F =
      (toSmallEtalePoint ybar).presheafFiberDesc
        (fun V v ↦ lowerShriekPresheafToCoproduct f ybar F v)
        (fun _ _ g v ↦ lowerShriekPresheafToCoproduct_naturality f ybar F g v) :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
