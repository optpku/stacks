module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldFiniteHomStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.InjectiveTargetAugmentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualNormalizedRootsTrace
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.ZMod

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldTraceStalkResolution
variable (k : Type u) [Field k] (n : ℕ) [hn : NeZero n]
abbrev A := ActualRootsModule.Coeff.{u} n

/-- Baer's criterion for the regular module over a nonzero finite cyclic ring.
Pulling the ideal back to ℤ gives a generator d with n = dc. The relation
c f(d) = 0 forces d to divide an integer representative of f(d). -/
theorem zmod_regular_baer (n : ℕ) [NeZero n] : Module.Baer (ZMod n) (ZMod n) := by
  intro I f
  let J : Ideal ℤ := I.comap (Int.castRingHom (ZMod n))
  let d : ℤ := Submodule.IsPrincipal.generator J
  have hd : (d : ZMod n) ∈ I := Submodule.IsPrincipal.generator_mem J
  have hnJ : (n : ℤ) ∈ J := by
    change ((n : ℤ) : ZMod n) ∈ I
    simpa using I.zero_mem
  obtain ⟨c, hc⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd J).1 hnJ
  have hc0 : c ≠ 0 := by
    intro h
    have : (n : ℤ) = 0 := by simpa [h] using hc
    exact NeZero.ne n (Int.natCast_eq_zero.mp this)
  let y : ZMod n := f ⟨d, hd⟩
  have hcy : (c : ZMod n) * y = 0 := by
    change (c : ZMod n) • f ⟨d, hd⟩ = 0
    rw [← map_smul]
    have hz : (c : ZMod n) • (⟨(d : ZMod n), hd⟩ : I) = 0 := by
      apply Subtype.ext
      change (c : ZMod n) * (d : ZMod n) = 0
      rw [← Int.cast_mul, mul_comm, ← hc]
      simp
    rw [hz, map_zero]
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective y
  have hct : (n : ℤ) ∣ c * t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa [ht] using hcy
  have hdt : d ∣ t := by
    rw [hc, mul_comm d c] at hct
    exact (mul_dvd_mul_iff_left hc0).1 hct
  obtain ⟨z, hz⟩ := hdt
  have hy : y = (d : ZMod n) * (z : ZMod n) := by
    rw [← ht, hz, Int.cast_mul]
  refine ⟨LinearMap.mulRight (ZMod n) (z : ZMod n), ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have ha : a ∈ J := hx
  obtain ⟨b, hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd J).1 ha
  have he : (⟨(a : ZMod n), hx⟩ : I) = (b : ZMod n) • ⟨(d : ZMod n), hd⟩ := by
    apply Subtype.ext
    change (a : ZMod n) = (b : ZMod n) * (d : ZMod n)
    rw [hb, Int.cast_mul, mul_comm]
  rw [he, map_smul]
  change (a : ZMod n) * (z : ZMod n) = (b : ZMod n) * y
  rw [hy, hb, Int.cast_mul]
  ring

include hn in
/-- Baer's criterion for Z/n: an ideal is dA with d dividing n. If d maps
to y, linearity gives (n/d)y=0, hence y=dz; multiplication by z extends the
map to A. ULift transports the same regular-module injectivity. This is
injectivity over A, not injectivity of the trivial Galois representation. -/
theorem regular_injective : Injective (ModuleCat.of (A.{u} n) (A.{u} n)) := by
  letI : Module.Injective (ZMod n) (ZMod n) := (zmod_regular_baer n).injective
  let e : ZMod n ≃+* A.{u} n := ULift.ringEquiv.symm
  letI : Module.Injective (A.{u} n) (A.{u} n) :=
    Module.Injective.of_ringEquiv e e.toSemilinearEquiv
  exact Module.injective_object_of_injective_module _ _

include hn in
/-- For finite A, the field stalk of an injective A-sheaf is injective as an
A-module. A Baer map from an ideal has finite image fixed by an open normal
U; quotient induction preserves its inclusion, so injectivity extends the
induced map. Evaluation at the identity coset gives the required extension.
No restriction-of-scalars R-to-A assertion is used. -/
theorem stalk_injective
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n)))
    [Injective J] : Injective ((FieldFiniteHomStalk.stalk k (A.{u} n)).obj J) := by
  let e := FieldModuleDescent.equivalence k (A.{u} n)
  letI : e.symm.functor.PreservesMonomorphisms := by
    change (FieldModuleDescent.inverse k (A.{u} n)).PreservesMonomorphisms
    infer_instance
  letI : Injective (e.functor.obj J) := e.symm.toAdjunction.map_injective J inferInstance
  exact CategoryTheory.Action.ModuleCat.OpenStabilizer.finite_ring_injective_underlying.{u + 1, u}
    (A.{u} n) Gal(AlgebraicClosure k/k) (e.functor.obj J)

variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n)))]

abbrev target := ResidualNormalizedRootsTrace.fieldTarget (k := k) n
abbrev stalk := FieldFiniteHomStalk.stalk k (A.{u} n)

/-- The actual field counit identifies this target stalk with the regular A-module. -/
def targetIso : (stalk k n).obj (target k n) ≅ ModuleCat.of (A.{u} n) (A.{u} n) :=
  FieldFiniteHomStalk.inverseStalkIso k (A.{u} n)
    (ResidualNormalizedRootsTrace.target (k := k) n)

theorem target_injective : Injective ((stalk k n).obj (target k n)) :=
  Injective.of_iso (targetIso k n).symm (regular_injective n)

/-- The exact stalk functor applied to the SAME field-target injective resolution. -/
def resolution : InjectiveResolution ((stalk k n).obj (target k n)) where
  cocomplex := ((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution (target k n)).cocomplex
  injective i := stalk_injective k n ((injectiveResolution (target k n)).cocomplex.X i)
  ι := ((HomologicalComplex.singleMapHomologicalComplex (stalk k n)
    (ComplexShape.up ℕ) 0).app (target k n)).inv ≫
    ((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (injectiveResolution (target k n)).ι
  quasiIso := by
    exact (quasiIso_iff_comp_left
      (((HomologicalComplex.singleMapHomologicalComplex (stalk k n)
        (ComplexShape.up ℕ) 0).app (target k n)).inv)
      (((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (injectiveResolution (target k n)).ι)).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology
        (injectiveResolution (target k n)).ι (stalk k n))

/-- A concrete contraction/comparison of the actual augmented stalk resolution.
The inverse is the standard recursive injective extension into the single A-module. -/
def augmentationEquivalence :=
  -- Local instance justification (proof-local temporary data): the actual target stalk is the regular self-injective Z/n module.
  letI := target_injective k n
  InjectiveTargetAugmentation.equivalence ((stalk k n).obj (target k n)) (resolution k n)

theorem augmentationEquivalence_hom :
    (augmentationEquivalence k n).hom = (resolution k n).ι := by
  -- Local instance justification (proof-local temporary data): this proof concerns the regular A-module stalk, not its Galois representation.
  letI := target_injective k n
  exact InjectiveTargetAugmentation.hom_eq _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual shift of the stalk augmentation agrees with the stalk of the
specified degree-two field augmentation, through the canonical single and
extension compositors. -/
def augmentationArrowIso :
    Arrow.mk (HomologicalComplex.extendMap (resolution k n).ι ResidualNormalizedRootsTrace.positiveTwo) ≅
    Arrow.mk (((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (ResidualNormalizedRootsTrace.fieldTargetNatMap (k := k) n)) :=
  Arrow.isoMk
    (HomologicalComplex.extendSingleIso ResidualNormalizedRootsTrace.positiveTwo
      ((stalk k n).obj (target k n)) 0 2 rfl ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (stalk k n)
        (ComplexShape.up ℕ) 2).app (target k n)).symm)
    (ResidualNormalizedRootsTrace.positiveTwo.mapAppIso (stalk k n)
      (injectiveResolution (target k n)).cocomplex).symm (by
      dsimp only [Arrow.mk]
      apply (cancel_epi (HomologicalComplex.extendSingleIso
        ResidualNormalizedRootsTrace.positiveTwo
        ((stalk k n).obj (target k n)) 0 2 rfl).inv).1
      apply HomologicalComplex.from_single_hom_ext
      simp [Arrow.hom, resolution, ResidualNormalizedRootsTrace.fieldTargetNatMap,
        HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_f _ ResidualNormalizedRootsTrace.positiveTwo (i := 0) (i' := 2) rfl,
        HomologicalComplex.extendSingleIso_inv_f,
        HomologicalComplex.extendSingleIso_hom_f,
        ComplexShape.Embedding.mapAppIso,
        ComplexShape.Embedding.mapComponentIso_of_eq ResidualNormalizedRootsTrace.positiveTwo
          _ _ (i := 0) (i' := 2) rfl,
        HomologicalComplex.comp_f])

variable {D : Type*} [Category* D] [Abelian D]
variable (F : ModuleCat.{u + 1} (A.{u} n) ⥤ D) [F.Additive]

set_option backward.isDefEq.respectTransparency false in
def extensionArrowIso {K L : CochainComplex (ModuleCat.{u + 1} (A.{u} n)) ℕ} (g : K ⟶ L) :
    Arrow.mk (HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) ResidualNormalizedRootsTrace.positiveTwo) ≅
    Arrow.mk ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (HomologicalComplex.extendMap g ResidualNormalizedRootsTrace.positiveTwo)) :=
  Arrow.isoMk (ResidualNormalizedRootsTrace.positiveTwo.mapAppIso F K).symm
    (ResidualNormalizedRootsTrace.positiveTwo.mapAppIso F L).symm (by
      simpa [ComplexShape.Embedding.mapFunctorIso, ComplexShape.Embedding.mapSource,
        ComplexShape.Embedding.mapTarget, ComplexShape.Embedding.extendFunctor] using
        ((ResidualNormalizedRootsTrace.positiveTwo.mapFunctorIso F).inv.naturality g).symm)

/-- Exact endpoint comparison after any additive functor; the maps are only
the specified single/extension isomorphisms and the actual augmentation. -/
def mappedAugmentationArrowIso :
    Arrow.mk (HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (resolution k n).ι)
      ResidualNormalizedRootsTrace.positiveTwo) ≅
    Arrow.mk ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (ResidualNormalizedRootsTrace.fieldTargetNatMap (k := k) n))) :=
  extensionArrowIso n F (resolution k n).ι ≪≫
  (F.mapHomologicalComplex (ComplexShape.up ℕ)).mapArrow.mapIso (augmentationArrowIso k n)

/-- Target-specific acyclicity: Hom may be nonexact, but it preserves the
actual contraction of this injective regular-A target resolution. -/
theorem mapped_fieldTargetNatMap_quasiIso :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (((stalk k n).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (ResidualNormalizedRootsTrace.fieldTargetNatMap (k := k) n))) := by
  -- Local instance justification (proof-local temporary data): regular A is injective at the geometric stalk, not in the Galois category.
  letI := target_injective k n
  -- Local instance justification (proof-local temporary data): this specific augmentation is a homotopy equivalence after F, with no exactness assumption on F.
  letI := InjectiveTargetAugmentation.mapped_augmentation_quasiIso
    ((stalk k n).obj (target k n)) (resolution k n) F
  -- Local instance justification (proof-local temporary data): extension by zero in degrees preserves this mapped augmentation's quasi-isomorphism.
  letI : QuasiIso (HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (resolution k n).ι)
      ResidualNormalizedRootsTrace.positiveTwo) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
  exact quasiIso_of_arrow_mk_iso _ _ (mappedAugmentationArrowIso k n F)

end FieldTraceStalkResolution
