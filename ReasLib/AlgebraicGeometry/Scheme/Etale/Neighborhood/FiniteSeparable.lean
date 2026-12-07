module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.RingHom.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.ResidueField
public import ReasLib.RingTheory.Etale.Point.FiniteSeparable
public import ReasLib.RingTheory.Etale.QuasiFinite.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.AffineFiniteOpen

@[expose] public section

universe u v

open CategoryTheory

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

namespace FiniteSeparableRealization

variable (S : Scheme.{u}) (s : S) (C : S.AffineOpenCover) (ci : C.I₀)
    (ap : {q : Spec (C.X ci) // C.f ci q = s})
    (k : Type v) [Field k] [Algebra (S.residueField s) k]
    [FiniteDimensional (S.residueField s) k]
    [Algebra.IsSeparable (S.residueField s) k]

/-- The actual pointed étale scheme and its residue ring equivalence.
The affine cover, its index, and a point over `s` are explicit inputs. The
pointed étale algebra and both residue maps come from the ring-level realization. -/
noncomputable def realization :
    Σ U : EtaleNeighborhood S s,
      U.toEtale.left.residueField U.point ≃+* k := by
  classical
  let R : CommRingCat.{u} := C.X ci
  let j : Spec R ⟶ S := C.f ci
  letI : IsOpenImmersion j := C.map_prop ci
  let p : Spec R := ap.1
  have hp : j p = s := ap.2
  letI : p.asIdeal.IsPrime := p.isPrime

  -- Both directions come from point transport and the two native residue isos.
  let baseIso : S.residueField s ≅ CommRingCat.of p.asIdeal.ResidueField :=
    (S.residueFieldCongr hp).symm ≪≫ asIso (j.residueFieldMap p) ≪≫
      Scheme.Spec.residueFieldIso R p
  let e : S.residueField s ≃+* p.asIdeal.ResidueField :=
    baseIso.commRingCatIsoToRingEquiv

  -- Retain the original κ(s)-algebra on k, and pull it back only along e.symm.
  letI : Algebra p.asIdeal.ResidueField k := Algebra.compHom k e.symm.toRingHom
  have he : (algebraMap p.asIdeal.ResidueField k).comp e.toRingHom =
      (RingEquiv.refl k).toRingHom.comp (algebraMap (S.residueField s) k) := by
    ext a
    change algebraMap (S.residueField s) k (e.symm (e a)) =
      algebraMap (S.residueField s) k a
    exact congrArg (algebraMap (S.residueField s) k) (e.symm_apply_apply a)
  letI : Module.Finite p.asIdeal.ResidueField k :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl k) he
  letI : Algebra.IsSeparable p.asIdeal.ResidueField k :=
    Algebra.IsSeparable.of_equiv_equiv e (RingEquiv.refl k) he

  -- The accepted ring-level provider supplies the actual pointed étale algebra.
  let E := PrimeSpectrum.EtalePoint.FiniteSeparableRealization.etalePoint p k
  letI : E.point.asIdeal.IsPrime := E.point.isPrime
  letI : Algebra p.asIdeal.ResidueField E.point.asIdeal.ResidueField :=
    E.residueFieldAlgebra
  let F := PrimeSpectrum.EtalePoint.FiniteSeparableRealization.residueEquiv p k
  let B : CommRingCat.{u} := CommRingCat.of E.carrier
  let q : Spec B := E.point
  let f : Spec B ⟶ Spec R :=
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E.carrier))
  have hfpoint : f q = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R E.carrier) E.point.asIdeal = p.asIdeal
    exact E.over.symm
  letI : AlgebraicGeometry.Etale f :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)
      (φ := CommRingCat.ofHom (algebraMap R E.carrier))).2
        ((RingHom.etale_algebraMap (R := R) (S := E.carrier)).2 E.etale)
  let g : Spec B ⟶ S := f ≫ j
  letI : AlgebraicGeometry.Etale g := AlgebraicGeometry.Etale.etale_comp f j
  have hpoint : g q = s := by
    change j (f q) = s
    exact (congrArg j hfpoint).trans hp
  let N : EtaleNeighborhood S s :=
    EtaleNeighborhood.of (Scheme.Etale.mk g) q hpoint

  -- No inverse is chosen: compose the native Spec residue iso with F itself.
  let σ : N.toEtale.left.residueField N.point ≃+* E.point.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso B q).commRingCatIsoToRingEquiv
  exact ⟨N, σ.trans F.toRingEquiv⟩

/-- The constructed étale neighbourhood, available without choosing an
existential witness. -/
noncomputable def neighborhood : EtaleNeighborhood S s :=
  (realization S s C ci ap k).1

/-- The two explicit residue maps, packaged as a ring equivalence. -/
noncomputable def residueRingEquiv :
    (neighborhood S s C ci ap k).toEtale.left.residueField (neighborhood S s C ci ap k).point ≃+* k :=
  (realization S s C ci ap k).2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the constructed residue equivalence over the original base.
This is the compatibility obligation formerly local to `exists_residueFieldEquiv`. -/
theorem residueRingEquiv_commutes (a : S.residueField s) :
    residueRingEquiv S s C ci ap k
      (algebraMap (S.residueField s)
        ((neighborhood S s C ci ap k).toEtale.left.residueField (neighborhood S s C ci ap k).point) a) =
      algebraMap (S.residueField s) k a := by
  classical
  let R : CommRingCat.{u} := C.X ci
  let j : Spec R ⟶ S := C.f ci
  letI : IsOpenImmersion j := C.map_prop ci
  let p : Spec R := ap.1
  have hp : j p = s := ap.2
  letI : p.asIdeal.IsPrime := p.isPrime
  let baseIso : S.residueField s ≅ CommRingCat.of p.asIdeal.ResidueField :=
    (S.residueFieldCongr hp).symm ≪≫ asIso (j.residueFieldMap p) ≪≫
      Scheme.Spec.residueFieldIso R p
  let e : S.residueField s ≃+* p.asIdeal.ResidueField :=
    baseIso.commRingCatIsoToRingEquiv
  letI : Algebra p.asIdeal.ResidueField k := Algebra.compHom k e.symm.toRingHom
  have he : (algebraMap p.asIdeal.ResidueField k).comp e.toRingHom =
      (RingEquiv.refl k).toRingHom.comp (algebraMap (S.residueField s) k) := by
    ext b
    exact congrArg (algebraMap (S.residueField s) k) (e.symm_apply_apply b)
  letI : Module.Finite p.asIdeal.ResidueField k :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl k) he
  letI : Algebra.IsSeparable p.asIdeal.ResidueField k :=
    Algebra.IsSeparable.of_equiv_equiv e (RingEquiv.refl k) he
  let E := PrimeSpectrum.EtalePoint.FiniteSeparableRealization.etalePoint p k
  letI : E.point.asIdeal.IsPrime := E.point.isPrime
  letI : Algebra p.asIdeal.ResidueField E.point.asIdeal.ResidueField := E.residueFieldAlgebra
  let F := PrimeSpectrum.EtalePoint.FiniteSeparableRealization.residueEquiv p k
  let B : CommRingCat.{u} := CommRingCat.of E.carrier
  let q : Spec B := E.point
  let f : Spec B ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R E.carrier))
  have hfpoint : f q = p := by
    apply PrimeSpectrum.ext
    exact E.over.symm
  let g := f ≫ j
  have hpoint : g q = s := (congrArg j hfpoint).trans hp
  have hn := AlgebraicGeometry.Scheme.QuasiFinite.AffineFiniteOpen.residueFieldMap_comp_transport f j g rfl
    q p s hfpoint hp hpoint
  have hs := AlgebraicGeometry.Scheme.QuasiFinite.AffineFiniteOpen.specResidueFieldMap_eq
    (CommRingCat.ofHom (algebraMap R E.carrier)) q p hfpoint
  have hmaps : (S.residueFieldCongr hpoint).inv ≫ g.residueFieldMap q ≫
      (Scheme.Spec.residueFieldIso B q).hom =
      CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom E.residueFieldMap := by
    rw [← Category.assoc, hn]
    simp only [Category.assoc]
    rw [hs]
    simp only [B, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have canonical {Y Z : Scheme.{u}} (t : Y ⟶ Z) (y : Y) (z : Z) (h : t y = z) :
      @algebraMap (Z.residueField z) (Y.residueField y) _ _
        (h ▸ Scheme.Hom.residueFieldAlgebra t y) =
      ((Z.residueFieldCongr h).inv ≫ t.residueFieldMap y).hom := by
    subst z
    rfl
  change F ((Scheme.Spec.residueFieldIso B q).hom
    (@algebraMap (S.residueField s) ((Spec B).residueField q) _ _
      (hpoint ▸ Scheme.Hom.residueFieldAlgebra g q) a)) = _
  rw [canonical]
  have hm := congrArg (fun t : S.residueField s ⟶ CommRingCat.of E.point.asIdeal.ResidueField ↦ t a) hmaps
  change F (((S.residueFieldCongr hpoint).inv ≫ g.residueFieldMap q ≫
    (Scheme.Spec.residueFieldIso B q).hom) a) = _
  rw [hm]
  change F (algebraMap p.asIdeal.ResidueField E.point.asIdeal.ResidueField (e a)) = _
  rw [F.commutes]
  exact congrArg (algebraMap (S.residueField s) k) (e.symm_apply_apply a)

/-- The explicit residue equivalence with its base-field compatibility. -/
noncomputable def residueEquiv :
    (neighborhood S s C ci ap k).toEtale.left.residueField (neighborhood S s C ci ap k).point ≃ₐ[S.residueField s] k :=
  AlgEquiv.ofRingEquiv (f := residueRingEquiv S s C ci ap k)
    (residueRingEquiv_commutes S s C ci ap k)

end FiniteSeparableRealization

/-- Every finite separable extension of the residue field at a point of a
scheme is realized by the residue field at the selected point of an étale
neighbourhood. -/
@[stacks 02LF]
theorem exists_residueFieldEquiv (S : Scheme.{u}) (s : S)
    (k : Type v) [Field k] [Algebra (S.residueField s) k]
    [FiniteDimensional (S.residueField s) k]
    [Algebra.IsSeparable (S.residueField s) k] :
    ∃ U : EtaleNeighborhood S s,
      Nonempty (U.toEtale.left.residueField U.point ≃ₐ[S.residueField s] k) := by
  classical
  let C := S.affineOpenCover
  let ci := C.idx s
  rcases C.covers s with ⟨p, hp⟩
  exact ⟨FiniteSeparableRealization.neighborhood S s C ci ⟨p, hp⟩ k,
    ⟨FiniteSeparableRealization.residueEquiv S s C ci ⟨p, hp⟩ k⟩⟩

/-- A single actual neighbourhood realizing the common Galois extension of
the separable parts of a finite family. No existence theorem is used to select it. -/
noncomputable def commonGaloisNeighborhood (S : Scheme.{u}) (s : S)
    (C : S.AffineOpenCover) (ci : C.I₀)
    (ap : {q : Spec (C.X ci) // C.f ci q = s})
    {ι : Type*} [Finite ι] (E : ι → Type v)
    [∀ i, Field (E i)] [∀ i, Algebra (S.residueField s) (E i)]
    [∀ i, FiniteDimensional (S.residueField s) (E i)] : EtaleNeighborhood S s :=
  FiniteSeparableRealization.neighborhood S s C ci ap
    (Algebra.Etale.QuasiFinite.commonGalois (S.residueField s) E)

/-- The specified common Galois extension is the residue field at the
constructed neighbourhood's selected point, as an extension of `κ(s)`. -/
noncomputable def commonGaloisResidueEquiv (S : Scheme.{u}) (s : S)
    (C : S.AffineOpenCover) (ci : C.I₀)
    (ap : {q : Spec (C.X ci) // C.f ci q = s})
    {ι : Type*} [Finite ι] (E : ι → Type v)
    [∀ i, Field (E i)] [∀ i, Algebra (S.residueField s) (E i)]
    [∀ i, FiniteDimensional (S.residueField s) (E i)] :
    (commonGaloisNeighborhood S s C ci ap E).toEtale.left.residueField
      (commonGaloisNeighborhood S s C ci ap E).point ≃ₐ[S.residueField s]
        Algebra.Etale.QuasiFinite.commonGalois (S.residueField s) E :=
  FiniteSeparableRealization.residueEquiv S s C ci ap _

namespace CommonGaloisBranches

variable (S : Scheme.{u}) (s : S) (C : S.AffineOpenCover) (ci : C.I₀)
    (ap : {q : Spec (C.X ci) // C.f ci q = s})
    {ι : Type*} [Finite ι] (E : ι → Type v)
    [∀ i, Field (E i)] [∀ i, Algebra (S.residueField s) (E i)]
    [∀ i, FiniteDimensional (S.residueField s) (E i)]

/-- The residue field at the actual selected point of the common neighbourhood. -/
noncomputable abbrev baseField := (commonGaloisNeighborhood S s C ci ap E).toEtale.left.residueField
  (commonGaloisNeighborhood S s C ci ap E).point

/-- The explicit inverse residue map embeds each maximal separable part into
`κ(u)`, where `u` is the selected point of the constructed neighbourhood. -/
noncomputable def separableEmbedding (i : ι) :
    separableClosure (S.residueField s) (E i) →ₐ[S.residueField s] baseField S s C ci ap E :=
  (commonGaloisResidueEquiv S s C ci ap E).symm.toAlgHom.comp
    (Algebra.Etale.QuasiFinite.separableEmbedding (S.residueField s) E i)

/-- Normality transported along the explicit residue equivalence. -/
theorem baseField_normal : Normal (S.residueField s) (baseField S s C ci ap E) :=
  Normal.of_algEquiv (commonGaloisResidueEquiv S s C ci ap E).symm

/-- All branches after base change to the actual neighbourhood residue field. -/
abbrev Branch (i : ι) :=
  Algebra.Etale.QuasiFinite.Branch (S.residueField s) E (L := baseField S s C ci ap E) i

/-- The branches over each original residue field form a finite set. -/
theorem branch_finite (i : ι) : Finite (Branch S s C ci ap E i) :=
  Algebra.Etale.QuasiFinite.branchFinite (S.residueField s) E i

/-- Every branch residue extension over `κ(u)` is finite. -/
theorem branch_residueField_finite (i : ι) (p : Branch S s C ci ap E i) :
    Module.Finite (baseField S s C ci ap E) p.asIdeal.ResidueField :=
  Algebra.Etale.QuasiFinite.branchResidueFieldFinite (S.residueField s) E p

/-- Every branch residue extension over `κ(u)` is purely inseparable. -/
theorem branch_residueField_isPurelyInseparable (i : ι) (p : Branch S s C ci ap E i) :
    IsPurelyInseparable (baseField S s C ci ap E) p.asIdeal.ResidueField := by
  letI := baseField_normal S s C ci ap E
  exact Algebra.Etale.QuasiFinite.branchResidueField_isPurelyInseparable
    (S.residueField s) E i (separableEmbedding S s C ci ap E i) p

end CommonGaloisBranches

end AlgebraicGeometry.Scheme.EtaleNeighborhood
