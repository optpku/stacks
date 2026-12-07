module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Data.Countable.Small
public import Mathlib.Logic.Small.Set
public import ReasLib.LinearAlgebra.LinearMap.Factorisation

@[expose] public section

/-!
# Linear maps factoring through projective modules

Projective and free factorisations retain their midpoint property on the chosen factorisation.
Their existence is exposed as a proposition, and the projective ones form a canonical submodule
of the linear hom module.

@stack 0G90
-/

universe u v w v' w' p

namespace LinearMap

section Semiring

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]
variable {M' : Type v'} [AddCommMonoid M'] [Module R M']
variable {N' : Type w'} [AddCommMonoid N'] [Module R N']

namespace Factorisation

/-- A linear-map factorisation with a projective midpoint. -/
@[stacks 0G90 "structured projective factorisation"]
structure Projective (f : M →ₗ[R] N) where
  /-- The underlying factorisation. -/
  base : Factorisation f
  /-- Projectivity of the selected midpoint. -/
  projective : Module.Projective R base.mid

/-- A linear-map factorisation with a free midpoint. -/
@[stacks 0G90 "structured free factorisation"]
abbrev Free (f : M →ₗ[R] N) :=
  { factorisation : Factorisation f // Module.Free R factorisation.mid }

namespace Projective

variable {f : M →ₗ[R] N}

/-- Build a projective factorisation from a projective midpoint and two maps. -/
@[stacks 0G90 "constructor for projective factorisations"]
def ofMaps (P : Type (max u v w)) [AddCommMonoid P] [Module R P]
    [Module.Projective R P] (fromSource : M →ₗ[R] P) (toTarget : P →ₗ[R] N)
    (factor : toTarget.comp fromSource = f) : Projective f where
  base :=
    { mid := SemimoduleCat.of R P
      fromSource := fromSource
      toTarget := toTarget
      factor := factor }
  projective := inferInstance

/-- The midpoint of a projective factorisation. -/
@[stacks 0G90 "midpoint of a projective factorisation"]
abbrev mid (F : Projective f) := F.base.mid

/-- The source map of a projective factorisation. -/
@[stacks 0G90 "source map of a projective factorisation"]
abbrev fromSource (F : Projective f) : M →ₗ[R] F.mid := F.base.fromSource

/-- The target map of a projective factorisation. -/
@[stacks 0G90 "target map of a projective factorisation"]
abbrev toTarget (F : Projective f) : F.mid →ₗ[R] N := F.base.toTarget

/-- The triangle equation of a projective factorisation. -/
theorem factor (F : Projective f) : F.toTarget.comp F.fromSource = f := by
  exact F.base.factor

end Projective

namespace Free

variable {f : M →ₗ[R] N}

/-- The underlying factorisation of a free factorisation. -/
abbrev base (F : Free f) : Factorisation f := F.val

/-- The selected midpoint of a free factorisation is free. -/
abbrev free (F : Free f) : Module.Free R F.base.mid := F.property

/-- Build a free factorisation from a free midpoint and two maps. -/
@[stacks 0G90 "constructor for free factorisations"]
def ofMaps (P : Type (max u v w)) [AddCommMonoid P] [Module R P]
    [Module.Free R P] (fromSource : M →ₗ[R] P) (toTarget : P →ₗ[R] N)
    (factor : toTarget.comp fromSource = f) : Free f :=
  ⟨Factorisation.ofMaps P fromSource toTarget factor, (inferInstance : Module.Free R P)⟩

/-- The midpoint of a free factorisation. -/
@[stacks 0G90 "midpoint of a free factorisation"]
abbrev mid (F : Free f) := F.base.mid

/-- The source map of a free factorisation. -/
@[stacks 0G90 "source map of a free factorisation"]
abbrev fromSource (F : Free f) : M →ₗ[R] F.mid := F.base.fromSource

/-- The target map of a free factorisation. -/
@[stacks 0G90 "target map of a free factorisation"]
abbrev toTarget (F : Free f) : F.mid →ₗ[R] N := F.base.toTarget

/-- The triangle equation of a free factorisation. -/
theorem factor (F : Free f) : F.toTarget.comp F.fromSource = f := by
  exact F.base.factor

/-- Forget freeness while retaining the induced projective factorisation. -/
@[stacks 0G90 "free factorisation as a projective factorisation"]
def toProjective (F : Free f) : Projective f where
  base := F.base
  projective := @Module.Projective.of_free R _ (F.base.mid : Type _) _ _ F.free

end Free

end Factorisation

/-- A linear map factors through a projective module. -/
@[stacks 0G90 "factorisation through a projective module"]
abbrev FactorsThroughProjective (f : M →ₗ[R] N) : Prop :=
  Nonempty (Factorisation.Projective f)

/-- A linear map factors through a free module. -/
@[stacks 0G90 "factorisation through a free module"]
abbrev FactorsThroughFree (f : M →ₗ[R] N) : Prop :=
  Nonempty (Factorisation.Free f)

/-- The zero map factors through a projective module. -/
theorem factorsThroughProjective_zero :
    FactorsThroughProjective (0 : M →ₗ[R] N) := by
  refine ⟨Factorisation.Projective.ofMaps (ULift.{max v w} R) 0 0 ?_⟩
  simp

/-- Every map with projective source factors through a projective module. -/
theorem FactorsThroughProjective.of_projective_source (f : M →ₗ[R] N)
    [Module.Projective R M] : f.FactorsThroughProjective := by
  let e : M ≃ₗ[R] ULift.{max u w} M := ULift.moduleEquiv.symm
  refine ⟨Factorisation.Projective.ofMaps (ULift.{max u w} M)
    e.toLinearMap (f.comp e.symm.toLinearMap) ?_⟩
  simp [LinearMap.comp_assoc]

/-- Every map with projective target factors through a projective module. -/
theorem FactorsThroughProjective.of_projective_target (f : M →ₗ[R] N)
    [Module.Projective R N] : f.FactorsThroughProjective := by
  let e : N ≃ₗ[R] ULift.{max u v} N := ULift.moduleEquiv.symm
  refine ⟨Factorisation.Projective.ofMaps (ULift.{max u v} N)
    (e.toLinearMap.comp f) e.symm.toLinearMap ?_⟩
  simp [LinearMap.comp_assoc]

/-- Projective-factor maps are closed under addition. -/
theorem FactorsThroughProjective.add {f g : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) (hg : g.FactorsThroughProjective) :
    (f + g).FactorsThroughProjective := by
  rcases hf with ⟨F⟩
  rcases hg with ⟨G⟩
  letI : Module.Projective R F.mid := F.projective
  letI : Module.Projective R G.mid := G.projective
  refine ⟨Factorisation.Projective.ofMaps (F.mid × G.mid)
    (F.fromSource.prod G.fromSource) (F.toTarget.coprod G.toTarget) ?_⟩
  ext x
  change F.toTarget (F.fromSource x) + G.toTarget (G.fromSource x) = f x + g x
  rw [← LinearMap.comp_apply, F.factor, ← LinearMap.comp_apply, G.factor]

/-- A free factorisation is a projective factorisation. -/
theorem FactorsThroughFree.projective {f : M →ₗ[R] N}
    (hf : f.FactorsThroughFree) : f.FactorsThroughProjective := by
  rcases hf with ⟨F⟩
  exact ⟨F.toProjective⟩

/-- A projective factorisation can be refined to a free factorisation. -/
theorem FactorsThroughProjective.free {f : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) : f.FactorsThroughFree := by
  rcases hf with ⟨F⟩
  obtain ⟨s, hs⟩ := F.projective.out
  let comb : (F.mid →₀ R) →ₗ[R] F.mid :=
    Finsupp.linearCombination R (fun x : F.mid => x)
  refine ⟨Factorisation.Free.ofMaps (F.mid →₀ R)
    (s.comp F.fromSource) (F.toTarget.comp comb) ?_⟩
  ext x
  change F.toTarget (comb (s (F.fromSource x))) = f x
  have hcomb : comb (s (F.fromSource x)) = F.fromSource x := by
    rw [show comb = Finsupp.linearCombination R (_root_.id : F.mid → F.mid) by
      dsimp [comb]
      congr 1]
    exact hs (F.fromSource x)
  rw [hcomb]
  exact congrArg (fun q : M →ₗ[R] N => q x) F.factor

/-- Factorisation through a projective module is equivalent to factorisation through a free module. -/
@[stacks 0G90 "(1), projective versus free factorisation"]
theorem FactorsThroughProjective.iff_free (f : M →ₗ[R] N) :
    f.FactorsThroughProjective ↔ f.FactorsThroughFree := by
  exact ⟨FactorsThroughProjective.free, FactorsThroughFree.projective⟩

/-- A projective midpoint in any universe gives a projective factorisation in the
endpoint universe, by retaining only the free basis indices used by the source. -/
theorem FactorsThroughProjective.of_maps {f : M →ₗ[R] N}
    (P : Type p) [AddCommMonoid P] [Module R P] [Module.Projective R P]
    (fromSource : M →ₗ[R] P) (toTarget : P →ₗ[R] N)
    (factor : toTarget.comp fromSource = f) : f.FactorsThroughProjective := by
  classical
  obtain ⟨split, hsplit⟩ := (inferInstance : Module.Projective R P).out
  let i : M →ₗ[R] (P →₀ R) := split.comp fromSource
  let S : Set P := ⋃ x : M, (↑(i x).support : Set P)
  letI : Small.{max u v w} M := small_lift.{v, max u w} M
  letI : Small.{max u v w} S := by
    dsimp [S]
    infer_instance
  let incl : Shrink.{max u v w} S → P := fun a => ((equivShrink S).symm a).val
  have incl_inj : Function.Injective incl :=
    Subtype.val_injective.comp (equivShrink S).symm.injective
  let lift : (Shrink.{max u v w} S →₀ R) →ₗ[R] (P →₀ R) :=
    Finsupp.lmapDomain R R incl
  let restrict : (P →₀ R) →ₗ[R] (Shrink.{max u v w} S →₀ R) :=
    Finsupp.lcomapDomain incl incl_inj
  let comb : (P →₀ R) →ₗ[R] P :=
    Finsupp.linearCombination R (fun x : P => x)
  have hsupport (x : M) : (↑(i x).support : Set P) ⊆ Set.range incl := by
    intro a ha
    refine ⟨equivShrink S ⟨a, Set.mem_iUnion.mpr ⟨x, ha⟩⟩, ?_⟩
    simp [incl]
  refine ⟨Factorisation.Projective.ofMaps (Shrink.{max u v w} S →₀ R)
    (restrict.comp i) ((toTarget.comp comb).comp lift) ?_⟩
  ext x
  change toTarget (comb (Finsupp.mapDomain incl
    (Finsupp.comapDomain incl (i x) incl_inj.injOn))) = f x
  rw [Finsupp.mapDomain_comapDomain incl incl_inj (i x) (hsupport x)]
  have hcomb : comb (i x) = fromSource x := by
    rw [show comb = Finsupp.linearCombination R (_root_.id : P → P) by
      dsimp [comb]
      congr 1]
    exact hsplit (fromSource x)
  rw [hcomb]
  exact congrArg (fun q : M →ₗ[R] N => q x) factor

/-- Projective factorisation is stable under precomposition. -/
theorem FactorsThroughProjective.precomp {f : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) (g : M' →ₗ[R] M) :
    (f.comp g).FactorsThroughProjective := by
  rcases hf with ⟨F⟩
  letI : Module.Projective R F.mid := F.projective
  exact FactorsThroughProjective.of_maps F.mid (F.fromSource.comp g) F.toTarget
    (by rw [← LinearMap.comp_assoc, F.factor])

/-- Projective factorisation is stable under postcomposition. -/
theorem FactorsThroughProjective.postcomp {f : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) (g : N →ₗ[R] N') :
    (g.comp f).FactorsThroughProjective := by
  rcases hf with ⟨F⟩
  letI : Module.Projective R F.mid := F.projective
  exact FactorsThroughProjective.of_maps F.mid F.fromSource (g.comp F.toTarget)
    (by rw [LinearMap.comp_assoc, F.factor])

/-- Arbitrary pre- and postcomposition preserve projective factorisation. -/
@[stacks 0G90 "(3), composition stability"]
theorem FactorsThroughProjective.comp {f : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) (g : M' →ₗ[R] M) (h : N →ₗ[R] N') :
    (h.comp (f.comp g)).FactorsThroughProjective := by
  exact (hf.precomp g).postcomp h

end Semiring

section CommSemiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]

/-- Projective-factor maps are closed under scalar multiplication. -/
theorem FactorsThroughProjective.smul (r : R) {f : M →ₗ[R] N}
    (hf : f.FactorsThroughProjective) : (r • f).FactorsThroughProjective := by
  rcases hf with ⟨F⟩
  letI : Module.Projective R F.mid := F.projective
  refine ⟨Factorisation.Projective.ofMaps F.mid F.fromSource (r • F.toTarget) ?_⟩
  ext x
  change r • F.toTarget (F.fromSource x) = r • f x
  rw [← LinearMap.comp_apply, F.factor]

/-- The submodule of linear maps which factor through a projective module. -/
@[stacks 0G90 "(2), projective-factor submodule"]
def projectiveFactors : Submodule R (M →ₗ[R] N) where
  carrier := FactorsThroughProjective
  zero_mem' := factorsThroughProjective_zero
  add_mem' := FactorsThroughProjective.add
  smul_mem' := FactorsThroughProjective.smul

/-- Membership in `projectiveFactors` is factorisation through a projective module. -/
theorem mem_projectiveFactors (f : M →ₗ[R] N) :
    f ∈ projectiveFactors (R := R) (M := M) (N := N) ↔ f.FactorsThroughProjective := Iff.rfl

end CommSemiring

end LinearMap
