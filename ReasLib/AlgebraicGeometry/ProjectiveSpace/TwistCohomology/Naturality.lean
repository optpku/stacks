module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap

/-!
# Naturality of projective-space twist cohomology

The standard cohomology descriptions of twisting sheaves are compatible with coefficient
homomorphisms and with multiplication by homogeneous polynomials.  The compatibility predicates
use one coherent family of cohomology identifications at every source, target and twist.
Coefficient compatibility uses the actual fraction-induced sheaf map and canonical forward
resolution comparisons with additive sheaf cohomology.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.twistingSheaf

variable {R R' : Type u} [CommRing R] [CommRing R']

/-- Multiplication by a homogeneous polynomial gives the canonical morphism between the
corresponding twisting sheaves. -/
noncomputable def mulHomogeneous (n : ℕ) (d : ℤ) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m) :
    twistingSheaf R n d ⟶ twistingSheaf R n (d + (m : ℤ)) :=
  @Proj.AssociatedModule.map
    R (MvPolynomial (Fin (n + 1)) R)
      (MvPolynomial (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R)
    _ _ _ _ _ _ _ _ _
    (Submodule R (MvPolynomial (Fin (n + 1)) R)) _ _
    (grading R n) _
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (grading R n)) (d + (m : ℤ)))
    (GradedModule.shiftDecomposition
      (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
    (GradedModule.shiftDecomposition
      (DirectSum.Decomposition.natToIntGrading (grading R n)) (d + (m : ℤ)))
    inferInstance inferInstance
    (LinearMap.mulLeft (MvPolynomial (Fin (n + 1)) R) f)
    (fun i g hg ↦ by
      have hg' : g ∈ gradedPiece R n (i + d) :=
        (GradedModule.mem_shiftGrading_iff
          (DirectSum.Decomposition.natToIntGrading (grading R n)) d i).mp hg
      apply (GradedModule.mem_shiftGrading_iff
        (DirectSum.Decomposition.natToIntGrading (grading R n))
        (d + (m : ℤ)) i).mpr
      change f * g ∈ gradedPiece R n (i + (d + (m : ℤ)))
      simpa [add_assoc] using
        mul_mem_gradedPiece R n (i + d) m f g hf hg')

/-- On a standard coordinate chart, homogeneous twist multiplication is multiplication of the
representing homogeneous fraction by the given polynomial. -/
theorem mulHomogeneous_on_coordinate (n : ℕ) (d : ℤ) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m)
    (i : Fin (n + 1))
    (z : Proj.AssociatedModule.away (grading R n)
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
      (⟨coordinate (R := R) n i, coordinate_mem_grading_one n i⟩ : grading R n 1)) :
    (((mulHomogeneous n d m f hf).val.app
        (op (coordinateBasicOpen (R := R) n i : (scheme R n).Opens))).hom
      (Proj.AssociatedModule.awaySection (grading R n)
        (GradedModule.shiftGrading
          (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
        (⟨coordinate (R := R) n i, coordinate_mem_grading_one n i⟩ : grading R n 1)
        Nat.zero_lt_one z)) =
      Proj.AssociatedModule.awaySection (grading R n)
        (GradedModule.shiftGrading
          (DirectSum.Decomposition.natToIntGrading (grading R n)) (d + (m : ℤ)))
        (⟨coordinate (R := R) n i, coordinate_mem_grading_one n i⟩ : grading R n 1)
        Nat.zero_lt_one
        (@Proj.AssociatedModule.localizedMap
          R (MvPolynomial (Fin (n + 1)) R)
            (MvPolynomial (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R)
          _ _ _ _ _ _ _ _ _
          (Submodule R (MvPolynomial (Fin (n + 1)) R)) _ _
          (grading R n) _
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading (grading R n)) (d + (m : ℤ)))
          (GradedModule.shiftDecomposition
            (DirectSum.Decomposition.natToIntGrading (grading R n)) d)
          (GradedModule.shiftDecomposition
            (DirectSum.Decomposition.natToIntGrading (grading R n)) (d + (m : ℤ)))
          inferInstance inferInstance
          (LinearMap.mulLeft (MvPolynomial (Fin (n + 1)) R) f)
          (fun j g hg ↦ by
            have hg' : g ∈ gradedPiece R n (j + d) :=
              (GradedModule.mem_shiftGrading_iff
                (DirectSum.Decomposition.natToIntGrading (grading R n)) d j).mp hg
            apply (GradedModule.mem_shiftGrading_iff
              (DirectSum.Decomposition.natToIntGrading (grading R n))
              (d + (m : ℤ)) j).mpr
            change f * g ∈ gradedPiece R n (j + (d + (m : ℤ)))
            simpa [add_assoc] using
              mul_mem_gradedPiece R n (j + d) m f g hf hg')
          (Submonoid.powers (coordinate (R := R) n i)) z) := sorry

/-- The coefficient homomorphism acts on the actual twisting sheaf by sending each
homogeneous fraction `a/s` to `φ(a)/φ(s)`, using the existing graded-map owner. -/
noncomputable def coefficientDirectImageHom (φ : R →+* R') (n : ℕ) (d : ℤ) :
    twistingSheaf R n d ⟶
      (Scheme.Modules.pushforward (Proj.AssociatedModule.GradedMap.fullMap
        (coefficientGradedRingHom φ n) (coefficientProjMapDomain_eq_top φ n))).obj (twistingSheaf R' n d) :=
  Proj.AssociatedModule.GradedMap.directImageHom
    (coefficientGradedRingHom φ n) (coefficientProjMapDomain_eq_top φ n) d

/-- Fixed source and target identifications intertwine the canonical coefficient-induced
cohomology map. Both sides are compared in additive sheaf cohomology using the specified
forward resolution comparison. These comparisons depend only on the ring, dimension, twist
and cohomological degree; no Čech isomorphism or sheaf map is existentially selected.
Since the target resolution comparison is invertible, this is exactly the ordinary
cohomology base-change square, expressed without choosing an inverse comparison. -/
def BaseChangeCompatibleWith (φ : R →+* R') (n : ℕ) (d : ℤ)
    (zeroIdent :
      Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0 ≅
        ModuleCat.of R (gradedPiece R n d))
    (topIdent :
      Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n ≅
        ModuleCat.of R (topCohomologyDual R n d))
    (zeroIdentTarget :
      Scheme.Hom.cohomology (toSpec R' n) (twistingSheaf R' n d) 0 ≅
        ModuleCat.of R' (gradedPiece R' n d))
    (topIdentTarget :
      Scheme.Hom.cohomology (toSpec R' n) (twistingSheaf R' n d) n ≅
        ModuleCat.of R' (topCohomologyDual R' n d)) : Prop :=
  (∀ x : Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0,
    Scheme.Hom.cohomologyMapToUnderlying (toSpec R n) (Proj.AssociatedModule.GradedMap.fullMap
        (coefficientGradedRingHom φ n) (coefficientProjMapDomain_eq_top φ n))
        (coefficientDirectImageHom φ n d) 0 x =
      Scheme.Hom.cohomologyUnderlyingComparison (toSpec R' n) (twistingSheaf R' n d) 0
        (zeroIdentTarget.inv (gradedPieceBaseChange φ n d (zeroIdent.hom x)))) ∧
  (∀ x : Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n,
    Scheme.Hom.cohomologyMapToUnderlying (toSpec R n) (Proj.AssociatedModule.GradedMap.fullMap
        (coefficientGradedRingHom φ n) (coefficientProjMapDomain_eq_top φ n))
        (coefficientDirectImageHom φ n d) n x =
      Scheme.Hom.cohomologyUnderlyingComparison (toSpec R' n) (twistingSheaf R' n d) n
        (topIdentTarget.inv (topCohomologyDualBaseChange φ n d (topIdent.hom x))))

/-- There are standard degree-zero and top-degree twist cohomology identifications compatible
with a given coefficient homomorphism. -/
def BaseChangeCompatible (φ : R →+* R') (n : ℕ) (d : ℤ) : Prop :=
    ∃ (zeroIdent :
        Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0 ≅
          ModuleCat.of R (gradedPiece R n d))
      (topIdent :
        Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n ≅
          ModuleCat.of R (topCohomologyDual R n d))
      (zeroIdentTarget :
        Scheme.Hom.cohomology (toSpec R' n) (twistingSheaf R' n d) 0 ≅
          ModuleCat.of R' (gradedPiece R' n d))
      (topIdentTarget :
        Scheme.Hom.cohomology (toSpec R' n) (twistingSheaf R' n d) n ≅
          ModuleCat.of R' (topCohomologyDual R' n d)),
      BaseChangeCompatibleWith φ n d zeroIdent topIdent zeroIdentTarget topIdentTarget

/-- Fixed standard degree-zero and top-degree cohomology identifications carry the cohomology
morphism induced by a homogeneous polynomial to multiplication and its contragredient. -/
def MulCompatibleWith (n : ℕ) (d : ℤ) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m)
    (zeroIdent :
      Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0 ≅
        ModuleCat.of R (gradedPiece R n d))
    (topIdent :
      Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n ≅
        ModuleCat.of R (topCohomologyDual R n d))
    (zeroIdentShift :
        Scheme.Hom.cohomology (toSpec R n)
            (twistingSheaf R n (d + (m : ℤ))) 0 ≅
          ModuleCat.of R (gradedPiece R n (d + (m : ℤ))))
    (topIdentShift :
        Scheme.Hom.cohomology (toSpec R n)
            (twistingSheaf R n (d + (m : ℤ))) n ≅
          ModuleCat.of R (topCohomologyDual R n (d + (m : ℤ)))) : Prop :=
    (∀ x : Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0,
      zeroIdentShift.hom
          (((Scheme.Hom.cohomologyFunctor (toSpec R n) 0).map
            (mulHomogeneous n d m f hf)) x) =
        mulMap R n d m f hf (zeroIdent.hom x)) ∧
    (∀ x : Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n,
      topIdentShift.hom
          (((Scheme.Hom.cohomologyFunctor (toSpec R n) n).map
            (mulHomogeneous n d m f hf)) x) =
        mulDual R n d m f hf (topIdent.hom x))

/-- There are standard degree-zero and top-degree twist cohomology identifications under which
a homogeneous polynomial acts by multiplication and its contragredient. -/
def MulCompatible (n : ℕ) (d : ℤ) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m) : Prop :=
    ∃ (zeroIdent :
        Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0 ≅
          ModuleCat.of R (gradedPiece R n d))
      (topIdent :
        Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n ≅
          ModuleCat.of R (topCohomologyDual R n d))
      (zeroIdentShift :
        Scheme.Hom.cohomology (toSpec R n)
            (twistingSheaf R n (d + (m : ℤ))) 0 ≅
          ModuleCat.of R (gradedPiece R n (d + (m : ℤ))))
      (topIdentShift :
        Scheme.Hom.cohomology (toSpec R n)
            (twistingSheaf R n (d + (m : ℤ))) n ≅
          ModuleCat.of R (topCohomologyDual R n (d + (m : ℤ)))),
      MulCompatibleWith n d m f hf zeroIdent topIdent zeroIdentShift topIdentShift

/-- A family of degree-zero identifications, indexed only by the coefficient ring, dimension
and twist. The positivity hypothesis excludes the exceptional negative twists on `ℙ⁰`. -/
abbrev ZeroIdentifications : Type (u + 1) :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (_ : 0 < n) (d : ℤ),
    Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) 0 ≅
      ModuleCat.of R (gradedPiece R n d)

/-- A family of top-degree identifications with the same indices as `ZeroIdentifications`. -/
abbrev TopIdentifications : Type (u + 1) :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (_ : 0 < n) (d : ℤ),
    Scheme.Hom.cohomology (toSpec R n) (twistingSheaf R n d) n ≅
      ModuleCat.of R (topCohomologyDual R n d)

/-- One family of cohomology identifications works simultaneously for every coefficient map
and every homogeneous polynomial. In particular the target and shifted identifications are
members of this same family, chosen before the maps and polynomials are quantified.
Coefficient compatibility uses the canonical fraction-induced sheaf map and fixed forward
resolution comparisons; none of these maps can absorb a change of the supplied identifications. -/
theorem cohomology_naturality_sharedIdentifications :
    ∃ (zeroIdent : ZeroIdentifications.{u}) (topIdent : TopIdentifications.{u}),
      (∀ (R R' : Type u) [CommRing R] [CommRing R'] (φ : R →+* R')
        (n : ℕ) (hn : 0 < n) (d : ℤ),
        BaseChangeCompatibleWith φ n d
          (zeroIdent R n hn d) (topIdent R n hn d)
          (zeroIdent R' n hn d) (topIdent R' n hn d)) ∧
      (∀ (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (d : ℤ) (m : ℕ)
        (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m),
        MulCompatibleWith n d m f hf
          (zeroIdent R n hn d) (topIdent R n hn d)
          (zeroIdent R n hn (d + (m : ℤ))) (topIdent R n hn (d + (m : ℤ)))) := sorry

/-- For every coefficient homomorphism, standard degree-zero and top-degree projective twist
cohomology identifications commute with coefficient base change. -/
theorem cohomology_baseChange (φ : R →+* R') (n : ℕ) (hn : 0 < n) (d : ℤ) :
    BaseChangeCompatible φ n d := by
  obtain ⟨zeroIdent, topIdent, hBaseChange, _⟩ :=
    cohomology_naturality_sharedIdentifications.{u}
  exact ⟨zeroIdent R n hn d, topIdent R n hn d,
    zeroIdent R' n hn d, topIdent R' n hn d, hBaseChange R R' φ n hn d⟩

/-- For positive-dimensional projective space, homogeneous multiplication acts by ordinary
multiplication on degree-zero cohomology and contragrediently on top cohomology. -/
theorem cohomology_mul_homogeneous (n : ℕ) (hn : 0 < n) (d : ℤ) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ grading R n m) :
    MulCompatible n d m f hf := by
  obtain ⟨zeroIdent, topIdent, _, hMul⟩ :=
    cohomology_naturality_sharedIdentifications.{u}
  exact ⟨zeroIdent R n hn d, topIdent R n hn d,
    zeroIdent R n hn (d + (m : ℤ)), topIdent R n hn (d + (m : ℤ)),
    hMul R n hn d m f hf⟩

/-- Standard descriptions of twisting-sheaf cohomology are separately natural under coefficient
homomorphisms and under multiplication by homogeneous polynomials. -/
theorem cohomology_naturality (φ : R →+* R') (n : ℕ) (hn : 0 < n)
    (d : ℤ) (m : ℕ) (f : MvPolynomial (Fin (n + 1)) R)
    (hf : f ∈ grading R n m) :
    BaseChangeCompatible φ n d ∧ MulCompatible n d m f hf :=
  ⟨cohomology_baseChange φ n hn d, cohomology_mul_homogeneous n hn d m f hf⟩

end AlgebraicGeometry.ProjectiveSpace.twistingSheaf
