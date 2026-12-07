module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Projective space over a scheme

Projective space over an arbitrary scheme is obtained by base change from the integral model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/-- Projective `n`-space over a scheme `S`, obtained by base change from projective `n`-space
over `ℤ`. -/
def ProjectiveSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S)
    (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) n))

namespace ProjectiveSpace

/-- The canonical projection from projective `n`-space over `S` to its base scheme `S`. -/
def toBase (n : ℕ) (S : Scheme.{u}) : ProjectiveSpace n S ⟶ S :=
  pullback.fst _ _

/-- Projective `n`-space over `S` is canonically a scheme over `S`. -/
@[simps -isSimp]
instance over (n : ℕ) (S : Scheme.{u}) : (ProjectiveSpace n S).CanonicallyOver S where
  hom := toBase n S

section Coefficients

variable {R R' : Type u} [CommRing R] [CommRing R']

/-- Applying a ring homomorphism coefficientwise to homogeneous polynomials defines a graded
ring homomorphism between the standard homogeneous coordinate rings. -/
def coefficientGradedRingHom (φ : R →+* R') (n : ℕ) :
    grading R n →+*ᵍ grading R' n where
  toRingHom := MvPolynomial.map φ
  map_mem hx := hx.map φ

@[simp] theorem coefficientGradedRingHom_C (φ : R →+* R') (n : ℕ) (r : R) :
    coefficientGradedRingHom φ n (MvPolynomial.C r) = MvPolynomial.C (φ r) := by
  simp [coefficientGradedRingHom]

@[simp] theorem coefficientGradedRingHom_X (φ : R →+* R') (n : ℕ) (i : Fin (n + 1)) :
    coefficientGradedRingHom φ n (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [coefficientGradedRingHom]

/-- The morphism of projective spectra induced by a coefficient homomorphism, defined on its
natural open domain. -/
noncomputable def coefficientProjMap (φ : R →+* R') (n : ℕ) :
    (projMapDomain (coefficientGradedRingHom φ n)).toScheme ⟶ scheme R n :=
  projMapMap (coefficientGradedRingHom φ n)

/-- The natural domain of the projective-spectrum morphism induced by a coefficient
homomorphism is all of the target projective space. -/
theorem coefficientProjMapDomain_eq_top (φ : R →+* R') (n : ℕ) :
    projMapDomain (coefficientGradedRingHom φ n) = ⊤ := by
  apply top_unique
  rw [← iSup_coordinateBasicOpen_eq_top (R := R') n]
  refine iSup_le fun i ↦ ?_
  simpa [coefficientGradedRingHom, coordinateBasicOpen, basicOpen, coordinate] using
    basicOpen_le_projMapDomain (coefficientGradedRingHom φ n) Nat.zero_lt_one
      (MvPolynomial.isHomogeneous_X R i)

/- The coefficient map on projective schemes is obtained by transporting the domain map along
the proved top-domain equality.  This is the canonical map induced by `MvPolynomial.map`; no
choice of an isomorphism is involved. -/
noncomputable def coefficientMap (φ : R →+* R') (n : ℕ) :
    scheme R' n ⟶ scheme R n :=
  (Scheme.topIso (scheme R' n)).inv ≫
    ((scheme R' n).isoOfEq (coefficientProjMapDomain_eq_top φ n).symm).hom ≫
    coefficientProjMap φ n

theorem coefficientMap_domain_factor (φ : R →+* R') (n : ℕ) :
    (Scheme.topIso (scheme R' n)).hom ≫ coefficientMap φ n =
      ((scheme R' n).isoOfEq (coefficientProjMapDomain_eq_top φ n).symm).hom ≫
        coefficientProjMap φ n := by
  simp [coefficientMap]

/-- Restricting the coefficient morphism to its original domain recovers the glued `Proj` map. -/
theorem coefficientMap_restrict (φ : R →+* R') (n : ℕ) :
    (projMapDomain (coefficientGradedRingHom φ n)).ι ≫ coefficientMap φ n =
      coefficientProjMap φ n := by
  apply (cancel_epi ((scheme R' n).isoOfEq
    (coefficientProjMapDomain_eq_top φ n).symm).hom).mp
  simp [coefficientMap]

/-- On every positive homogeneous chart (in particular `D₊(Tᵢ)`), coefficient change is
induced by the explicit homogeneous-localization map. -/
theorem coefficientMap_awayι (φ : R →+* R') (n : ℕ)
    {f : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hf : f ∈ grading R n d) (hd : 0 < d) :
    Proj.awayι (grading R' n) (coefficientGradedRingHom φ n f)
        ((coefficientGradedRingHom φ n).map_mem hf) hd ≫ coefficientMap φ n =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (coefficientGradedRingHom φ n) f)) ≫
          Proj.awayι (grading R n) f hf hd := by
  let g := coefficientGradedRingHom φ n
  let a : PositiveHomogeneous (grading R n) := ⟨f, d, hd, hf⟩
  have h : (scheme R' n).homOfLE (basicOpen_le_projMapDomain g hd hf) ≫
      coefficientProjMap φ n = projMapBasicOpenMap g a :=
    (projMapOpenCover g).ι_glueMorphisms (projMapBasicOpenMap g)
      (projMapBasicOpenMap_compatible g) a
  apply (cancel_epi (Proj.basicOpenIsoSpec (grading R' n) (g f)
    (g.map_mem hf) hd).hom).mp
  simp only [Proj.awayι, Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  change (Proj.basicOpen (grading R' n) (g f)).ι ≫ coefficientMap φ n =
    projMapBasicOpenMap g a
  rw [← h, ← coefficientMap_restrict, Scheme.homOfLE_ι_assoc]

/-- The glued coefficient map commutes with the maps to the affine coefficient spectra.
The proof checks constants on homogeneous affine charts. -/
theorem coefficientProjMap_toSpec (φ : R →+* R') (n : ℕ) :
    coefficientProjMap φ n ≫ toSpec R n =
      (projMapDomain (coefficientGradedRingHom φ n)).ι ≫
        toSpec R' n ≫ Spec.map (CommRingCat.ofHom φ) := by
  let g := coefficientGradedRingHom φ n
  refine (projMapOpenCover g).hom_ext _ _ fun f ↦ ?_
  change (projMapOpenCover g).f f ≫ projMapMap g ≫ toSpec R n = _
  rw [reassoc_of% (show (projMapOpenCover g).f f ≫ projMapMap g = projMapBasicOpenMap g f from
    (projMapOpenCover g).ι_glueMorphisms _ _ f)]
  change projMapBasicOpenMap g f ≫ toSpec R n =
    (scheme R' n).homOfLE (basicOpen_le_projMapDomain g f.degree_pos f.mem_degree) ≫
      (projMapDomain g).ι ≫ toSpec R' n ≫ Spec.map (CommRingCat.ofHom φ)
  rw [Scheme.homOfLE_ι_assoc]
  apply (cancel_epi (Proj.basicOpenIsoSpec (grading R' n) (g f.val)
    (g.map_mem f.mem_degree) f.degree_pos).inv).mp
  simp only [projMapBasicOpenMap, Category.assoc,
    Proj.basicOpenIsoSpec_inv_ι_assoc, toSpec, Proj.awayι_toSpecZero_assoc]
  erw [Iso.inv_hom_id_assoc]
  change Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map g f.val)) ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading R n) _)) ≫
      Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv R n).symm.toRingHom) =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading R' n) _)) ≫
      Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv R' n).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change HomogeneousLocalization.map g
      (by rintro _ ⟨m, rfl⟩; exact ⟨m, by simp⟩)
      (HomogeneousLocalization.mk ⟨0, degreeZeroC R n r, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, degreeZeroC R' n (φ r), 1, one_mem _⟩
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.val_mk, degreeZeroC, g, coefficientGradedRingHom]

/-- Coefficient change commutes with the standard projective-space structure maps. -/
theorem coefficientMap_toSpec (φ : R →+* R') (n : ℕ) :
    coefficientMap φ n ≫ toSpec R n =
      toSpec R' n ≫ Spec.map (CommRingCat.ofHom φ) := by
  simp only [coefficientMap, Category.assoc, coefficientProjMap_toSpec,
    Scheme.isoOfEq_hom_ι_assoc, Scheme.toIso_inv_ι_assoc]

end Coefficients

end ProjectiveSpace
end AlgebraicGeometry
