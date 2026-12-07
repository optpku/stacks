module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal

/-!
# Wedge multiplication on relative de Rham complexes of ringed spaces

The wedge product on a ringed site specializes along the inverse-image structure map of a
morphism of ringed spaces.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham

variable {X S : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

/-- The canonical wedge morphism on the relative de Rham complex of a ringed-space morphism. -/
noncomputable abbrev wedge (f : X ⟶ S) :
    HomologicalComplex.tensorObj (complex f) (complex f) ⟶ complex f :=
  SheafOfModules.RingedSite.DeRham.wedge (structureMap f)

/-- The homogeneous component of the ringed-space wedge is the canonical exterior product. -/
theorem wedge_component (f : X ⟶ S) (p q : ℕ) :
    HomologicalComplex.Monoidal.tensorHomComponent (wedge f) p q =
      SheafOfModules.RingedSite.DeRham.wedgeComponent (structureMap f) p q := sorry

/-- Wedge on the actual integer-indexed de Rham tensor total. -/
noncomputable def wedgeInt {X S : RingedSpace.{u}} (h : X ⟶ S) :
    HomologicalComplex.tensorObj ((complex h).extend embeddingUpNat)
      ((complex h).extend embeddingUpNat) ⟶ (complex h).extend embeddingUpNat :=
  embeddingUpNat.extendTensorHom (complex h) (complex h) ≫
    HomologicalComplex.extendMap (wedge h) embeddingUpNat

/-- The non-negative homogeneous component is the tensor-extension comparison followed by the
extended ordinary wedge map. -/
theorem wedgeInt_f_nonneg {X S : RingedSpace.{u}} (h : X ⟶ S) (p q : ℕ) :
    (wedgeInt h).f ((p : ℤ) + (q : ℤ)) =
      (embeddingUpNat.extendTensorHom (complex h) (complex h)).f ((p : ℤ) + (q : ℤ)) ≫
        (HomologicalComplex.extendMap (wedge h) embeddingUpNat).f ((p : ℤ) + (q : ℤ)) := rfl

/-- All negative homogeneous components of the integer wedge are zero. -/
theorem wedgeInt_f_neg {X S : RingedSpace.{u}} (h : X ⟶ S) (p : ℕ) :
    (wedgeInt h).f (-((p + 1 : ℕ) : ℤ)) = 0 := by
  apply embeddingUpNat.extendTensor_hom_ext (K := complex h) (L := complex h)
  intro i j hij
  exfalso
  have hij' : ((i + j : ℕ) : ℤ) = -((p + 1 : ℕ) : ℤ) := by
    simpa [embeddingUpNat] using hij
  have hnon : (0 : ℤ) ≤ ((i + j : ℕ) : ℤ) := by positivity
  have hp : (0 : ℤ) < ((p + 1 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.zero_lt_succ p)
  have hneg : -((p + 1 : ℕ) : ℤ) < 0 := neg_lt_zero.mpr hp
  have : ((i + j : ℕ) : ℤ) < 0 := by rw [hij']; exact hneg
  exact (not_lt_of_ge hnon) this

end AlgebraicGeometry.RingedSpace.DeRham
