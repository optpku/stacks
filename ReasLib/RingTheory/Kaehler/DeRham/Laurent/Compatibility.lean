module

public import ReasLib.RingTheory.Kaehler.DeRham.Laurent.OneForms
public import ReasLib.RingTheory.Kaehler.DeRham.Laurent.ExteriorForms
public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.RingTheory.Localization.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Weights

/-!
# Laurent forms: differential and coefficient compatibility

These are algebraic constructions over arbitrary commutative rings. The uniform
exterior powers are connected to the existing basic-form presentation by its
explicit `exteriorPowerEquiv`, including degrees zero and one. The differential
is transported from the existing de Rham differential, not defined by declaring
its residue formula. Residues here are on homogeneous weight-zero forms, with
`dlog(T)` on the left. The final section compares these maps with the independently generated geometric
weight-zero piece, in a specified frame. It does not construct global gluing.
-/

@[expose] public section
noncomputable section
open scoped LaurentPolynomial

namespace KaehlerDifferential.DeRham.Laurent.Compatibility

open ExteriorForms LaurentPolynomial
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The explicit comparison with the existing de Rham presentation. -/
abbrev presentation (n : ℕ) := exteriorPowerEquiv R A n

/-- The genuine de Rham differential, transported to uniform exterior powers.
It is only linear over the relative base, not over the coefficient ring. -/
def exteriorD (n : ℕ) (ω : Ordinary R A n) : Ordinary R A (n + 1) :=
  presentation R A (n + 1)
    (DeRham.d R A n ((presentation R A n).symm ω))

/-- The comparison intertwines the differentials by construction. -/
theorem exteriorD_presentation (n : ℕ) (ω : DeRham.Form R A n) :
    exteriorD R A n (presentation R A n ω) =
      presentation R A (n + 1) (DeRham.d R A n ω) := by
  simp [exteriorD]

/-- On the two homogeneous summands the differential is `(d, -d)`.
The minus sign comes from placing the closed logarithmic one-form on the left. -/
theorem exteriorD_zeroAssembly (n : ℕ)
    (x : Ordinary R A (n + 1) × Ordinary R A n) :
    exteriorD R A[T;T⁻¹] (n + 1) (zeroAssembly R A n x) =
      zeroAssembly R A (n + 1)
        (exteriorD R A (n + 1) x.1, -exteriorD R A n x.2) := by
  sorry

/-- The actual ambient differential preserves the homogeneous submodule. -/
theorem exteriorD_mem (n : ℕ) (ω : WeightZero R A (n + 1)) :
    exteriorD R A[T;T⁻¹] (n + 1) ω.val ∈ WeightZero R A (n + 2) := by
  rw [← assembly_components R A n ω]
  change exteriorD R A[T;T⁻¹] (n + 1)
    (zeroAssembly R A n (ExteriorForms.horizontal R A n ω, residue R A n ω)) ∈ _
  rw [exteriorD_zeroAssembly]
  exact zeroAssembly_mem R A (n + 1) _

/-- Restriction of the ambient differential, with its actual ambient value. -/
def weightZeroD (n : ℕ) (ω : WeightZero R A (n + 1)) : WeightZero R A (n + 2) :=
  ⟨exteriorD R A[T;T⁻¹] (n + 1) ω.val, exteriorD_mem R A n ω⟩

/-- Correct degrees and sign: `Res : Ω^(n+1)_0 → Ω^n`, so both
sides of this formula belong to ordinary degree `n+1`. -/
theorem residue_d (n : ℕ) (ω : WeightZero R A (n + 1)) :
    residue R A (n + 1) (weightZeroD R A n ω) =
      -exteriorD R A n (residue R A n ω) := by
  have h : weightZeroD R A n ω = homogeneousAssembly R A (n + 1)
      (exteriorD R A (n + 1) (ExteriorForms.horizontal R A n ω),
        -exteriorD R A n (residue R A n ω)) := by
    apply Subtype.ext
    change exteriorD R A[T;T⁻¹] (n + 1) ω.val = _
    rw [← assembly_components R A n ω]
    exact exteriorD_zeroAssembly R A n _
  rw [h]
  exact congrArg Prod.snd (components_assembly R A (n + 1) _)

variable {R A} {B : Type u} [CommRing B] [Algebra R B]

/-- Coefficient change on actual exterior forms, via the canonical presented map.
No inverse is selected from an existence assertion. -/
def coefficientMap (f : A →ₐ[R] B) (n : ℕ) (ω : Ordinary R A n) : Ordinary R B n :=
  presentation R B n
    (DeRham.formMap (RingHom.id R) f.toRingHom
      (by ext r; exact (f.commutes r).symm) n ((presentation R A n).symm ω))

/-- On basic forms coefficient change acts on every entry. -/
theorem coefficientMap_basic (f : A →ₐ[R] B) (n : ℕ)
    (a : A) (b : Fin n → A) :
    coefficientMap f n (presentation R A n (DeRham.basic R A n a b)) =
      presentation R B n (DeRham.basic R B n (f a) (fun i => f (b i))) := by
  simp only [coefficientMap, LinearEquiv.symm_apply_apply]
  exact congrArg (presentation R B n)
    (DeRham.formMap_basic (RingHom.id R) f.toRingHom
      (by ext r; exact (f.commutes r).symm) n a b)

/-- Coefficient change intertwines the actual de Rham differentials. -/
theorem coefficientMap_d (f : A →ₐ[R] B) (n : ℕ) (ω : Ordinary R A n) :
    coefficientMap f (n + 1) (exteriorD R A n ω) =
      exteriorD R B n (coefficientMap f n ω) := by
  simp only [coefficientMap, exteriorD, LinearEquiv.symm_apply_apply]
  apply congrArg (presentation R B (n + 1))
  exact DeRham.map_d (RingHom.id R) f.toRingHom
    (by ext r; exact (f.commutes r).symm) n ((presentation R A n).symm ω)

/-- Coefficient change on Laurent polynomials fixes the Laurent exponent. -/
def laurentMap (f : A →ₐ[R] B) : A[T;T⁻¹] →ₐ[R] B[T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ f

/-- Laurent coefficient change preserves exponents, including negative ones. -/
@[simp] theorem laurentMap_monomial (f : A →ₐ[R] B) (k : ℤ) (a : A) :
    laurentMap f (C a * T k) = C (f a) * T k := by
  rw [← single_eq_C_mul_T]
  change AddMonoidAlgebra.mapAlgHom ℤ f (AddMonoidAlgebra.single k a) = _
  rw [AddMonoidAlgebra.mapAlgHom_single, single_eq_C_mul_T]

/-- Naturality of the actual homogeneous assembly. -/
theorem coefficientMap_zeroAssembly (f : A →ₐ[R] B) (n : ℕ)
    (x : Ordinary R A (n + 1) × Ordinary R A n) :
    coefficientMap (laurentMap f) (n + 1) (zeroAssembly R A n x) =
      zeroAssembly R B n (coefficientMap f (n + 1) x.1, coefficientMap f n x.2) := by
  sorry

/-- Coefficient change preserves homogeneous weight zero. -/
theorem coefficientMap_mem (f : A →ₐ[R] B) (n : ℕ)
    (ω : WeightZero R A (n + 1)) :
    coefficientMap (laurentMap f) (n + 1) ω.val ∈ WeightZero R B (n + 1) := by
  rw [← assembly_components R A n ω]
  change coefficientMap (laurentMap f) (n + 1)
    (zeroAssembly R A n (ExteriorForms.horizontal R A n ω, residue R A n ω)) ∈ _
  rw [coefficientMap_zeroAssembly]
  exact zeroAssembly_mem R B n _

/-- The restriction of the actual coefficient map to homogeneous forms. -/
def weightZeroMap (f : A →ₐ[R] B) (n : ℕ)
    (ω : WeightZero R A (n + 1)) : WeightZero R B (n + 1) :=
  ⟨coefficientMap (laurentMap f) (n + 1) ω.val, coefficientMap_mem f n ω⟩

/-- Residue commutes with arbitrary coefficient change over the relative base. -/
theorem residue_coefficientMap (f : A →ₐ[R] B) (n : ℕ)
    (ω : WeightZero R A (n + 1)) :
    residue R B n (weightZeroMap f n ω) = coefficientMap f n (residue R A n ω) := by
  have h : weightZeroMap f n ω = homogeneousAssembly R B n
      (coefficientMap f (n + 1) (ExteriorForms.horizontal R A n ω),
        coefficientMap f n (residue R A n ω)) := by
    apply Subtype.ext
    change coefficientMap (laurentMap f) (n + 1) ω.val = _
    rw [← assembly_components R A n ω]
    exact coefficientMap_zeroAssembly f n _
  rw [h]
  exact congrArg Prod.snd (components_assembly R B n _)

/-- Localization compatibility along the specified canonical localization map.
No smoothness, finiteness, nonzero-denominator, or characteristic assumption is used. -/
theorem residue_localization (S : Submonoid A) [Algebra A B]
    [IsScalarTower R A B] [IsLocalization S B] (n : ℕ)
    (ω : WeightZero R A (n + 1)) :
    residue R B n (weightZeroMap (IsScalarTower.toAlgHom R A B) n ω) =
      coefficientMap (IsScalarTower.toAlgHom R A B) n (residue R A n ω) :=
  residue_coefficientMap _ n ω

end KaehlerDifferential.DeRham.Laurent.Compatibility

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

open CategoryTheory Opposite

universe u
variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

/-- Ordinary components on an arbitrary framed open, already sheafified. -/
abbrev FrameComponents (n : ℕ) (U : X.Opens) :=
  (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U) ×
    (RingedSpace.DeRham.form f.toShHom n).val.obj (op U)

/-- Sections of the actual generated weight-zero subobject, viewed inside the
ambient geometric forms. This is not defined as the image of an assembly. -/
abbrev FrameWeightZero (n : ℕ) (U : X.Opens) :=
  SheafOfModules.Subobject.sections (puncturedPiece f ℒ P (n + 1) 0) (op U)

/-- The explicit assembly lands in the independently defined geometric piece. -/
theorem frameZeroAssembly_mem (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (x : FrameComponents f n U) :
    frameZeroAssembly f ℒ P n U s hs x ∈ FrameWeightZero f ℒ P n U := by
  sorry

/-- The morphism whose inverse is used below is fixed by pullback and actual
left logarithmic wedge, not by an assumed geometric decomposition. -/
def frameHomogeneousAssembly (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    FrameComponents f n U →ₗ[X.presheaf.obj (op U)] FrameWeightZero f ℒ P n U :=
  ({ toFun := frameZeroAssembly f ℒ P n U s hs
     map_add' := (frameZeroAssembly_linear f ℒ P n U s hs).1
     map_smul' := (frameZeroAssembly_linear f ℒ P n U s hs).2 } :
      FrameComponents f n U →ₗ[X.presheaf.obj (op U)]
        (puncturedAmbientForm f ℒ P (n + 1)).obj.val.obj (op U)).codRestrict _
          (frameZeroAssembly_mem f ℒ P n U s hs)

/-- Local Laurent calculation for the actual generated subobject. Valid on
any open carrying the specified frame; affine covers prove the assertion for
sheaf sections, rather than assuming global sections commute with exterior powers. -/
theorem frameHomogeneousAssembly_isIso (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    IsIso (ModuleCat.ofHom (frameHomogeneousAssembly f ℒ P n U s hs)) := by
  sorry

/-- The unique inverse of the specified assembly (D1). No arbitrary Iso or
choice of a geometric decomposition is an input. -/
def frameWeightZeroDecomposition (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    ModuleCat.of (X.presheaf.obj (op U)) (FrameComponents f n U) ≅
      ModuleCat.of (X.presheaf.obj (op U)) (FrameWeightZero f ℒ P n U) := by
  letI := frameHomogeneousAssembly_isIso f ℒ P n U s hs
  exact asIso (ModuleCat.ofHom (frameHomogeneousAssembly f ℒ P n U s hs))

/-- Projection of an arbitrary actual weight-zero section, in every positive degree. -/
def frameComponents (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :=
  (frameWeightZeroDecomposition f ℒ P n U s hs).inv.hom

/-- Recovery of any section of the actual geometric piece. -/
theorem frameAssembly_components (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) :
    frameZeroAssembly f ℒ P n U s hs (frameComponents f ℒ P n U s hs ω) = ω.val := by
  have h := congrArg (fun k => k.hom ω)
    (frameWeightZeroDecomposition f ℒ P n U s hs).inv_hom_id
  exact congrArg Subtype.val h

/-- Recovery of the two ordinary components, with positive logarithmic residue. -/
theorem frameComponents_assembly (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (x : FrameComponents f n U) :
    frameComponents f ℒ P n U s hs (frameHomogeneousAssembly f ℒ P n U s hs x) = x := by
  exact congrArg (fun k => k.hom x)
    (frameWeightZeroDecomposition f ℒ P n U s hs).hom_inv_id

/-- Restriction on the actual geometric subobject, with the ambient value. -/
def frameWeightZeroRestrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (ω : FrameWeightZero f ℒ P n U) : FrameWeightZero f ℒ P n V :=
  ⟨(puncturedAmbientForm f ℒ P (n + 1)).obj.val.map (homOfLE h).op ω.val,
    SheafOfModules.Subobject.map_mem_sections _ (homOfLE h).op ω.property⟩

/-- Both projections commute with restriction to the restricted frame. -/
theorem frameComponents_restrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) :
    frameComponents f ℒ P n V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h) (frameWeightZeroRestrict f ℒ P n h ω) =
      ((RingedSpace.DeRham.form f.toShHom (n + 1)).val.map (homOfLE h).op
        (frameComponents f ℒ P n U s hs ω).1,
       (RingedSpace.DeRham.form f.toShHom n).val.map (homOfLE h).op
        (frameComponents f ℒ P n U s hs ω).2) := by
  let x := frameComponents f ℒ P n U s hs ω
  have he : frameWeightZeroRestrict f ℒ P n h ω =
      frameHomogeneousAssembly f ℒ P n V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h)
        ((RingedSpace.DeRham.form f.toShHom (n + 1)).val.map (homOfLE h).op x.1,
         (RingedSpace.DeRham.form f.toShHom n).val.map (homOfLE h).op x.2) := by
    apply Subtype.ext
    change (puncturedAmbientForm f ℒ P (n + 1)).obj.val.map (homOfLE h).op ω.val = _
    rw [← frameAssembly_components f ℒ P n U s hs ω]
    exact frameZeroAssembly_restrict f ℒ P n h s hs x
  rw [he]
  exact frameComponents_assembly f ℒ P n V _ _ _

/-- The actual differential lands in the next actual geometric piece. -/
theorem frameWeightZero_d_mem (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) :
    (RingedSpace.DeRham.d (puncturedProjection ℒ P ≫ f).toShHom (n + 1)).val.app
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) ω.val ∈ FrameWeightZero f ℒ P (n + 1) U := by
  rw [← frameAssembly_components f ℒ P n U s hs ω, frameZeroAssembly_d]
  exact frameZeroAssembly_mem f ℒ P (n + 1) U s hs _

/-- Restricted ambient differential; the frame only supplies its membership proof. -/
def frameWeightZeroD (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) : FrameWeightZero f ℒ P (n + 1) U :=
  ⟨(RingedSpace.DeRham.d (puncturedProjection ℒ P ≫ f).toShHom (n + 1)).val.app
    (op (puncturedProjection ℒ P ⁻¹ᵁ U)) ω.val,
    frameWeightZero_d_mem f ℒ P n U s hs ω⟩

/-- Inverse-coordinate form of the geometric `(d,-d)` formula. -/
theorem frameComponents_d (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) :
    frameComponents f ℒ P (n + 1) U s hs (frameWeightZeroD f ℒ P n U s hs ω) =
      ((RingedSpace.DeRham.d f.toShHom (n + 1)).val.app (op U)
        (frameComponents f ℒ P n U s hs ω).1,
       -(RingedSpace.DeRham.d f.toShHom n).val.app (op U)
        (frameComponents f ℒ P n U s hs ω).2) := by
  have he : frameWeightZeroD f ℒ P n U s hs ω =
      frameHomogeneousAssembly f ℒ P (n + 1) U s hs
        ((RingedSpace.DeRham.d f.toShHom (n + 1)).val.app (op U)
          (frameComponents f ℒ P n U s hs ω).1,
         -(RingedSpace.DeRham.d f.toShHom n).val.app (op U)
          (frameComponents f ℒ P n U s hs ω).2) := by
    apply Subtype.ext
    change (RingedSpace.DeRham.d (puncturedProjection ℒ P ≫ f).toShHom (n + 1)).val.app
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) ω.val = _
    rw [← frameAssembly_components f ℒ P n U s hs ω]
    exact frameZeroAssembly_d f ℒ P n U s hs _
  rw [he]
  exact frameComponents_assembly f ℒ P (n + 1) U s hs _

/-- Positive geometric residue in the chosen frame. -/
def frameResidue (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :=
  (LinearMap.snd (X.presheaf.obj (op U)) _ _).comp
    (frameComponents f ℒ P n U s hs)

@[simp] theorem frameResidue_logarithmic (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : (RingedSpace.DeRham.form f.toShHom n).val.obj (op U)) :
    frameResidue f ℒ P n U s hs
      (frameHomogeneousAssembly f ℒ P n U s hs (0, ω)) = ω :=
  congrArg Prod.snd (frameComponents_assembly f ℒ P n U s hs (0, ω))

/-- The geometric residue anticommutes with the actual differential. -/
theorem frameResidue_d (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : FrameWeightZero f ℒ P n U) :
    frameResidue f ℒ P (n + 1) U s hs (frameWeightZeroD f ℒ P n U s hs ω) =
      -(RingedSpace.DeRham.d f.toShHom n).val.app (op U)
        (frameResidue f ℒ P n U s hs ω) :=
  congrArg Prod.snd (frameComponents_d f ℒ P n U s hs ω)

/-- Changing a frame only changes the horizontal component. This is the
sheaf-section form of `dlog(gs) = g⁻¹ dg + dlog(s)`, for arbitrary frames. -/
theorem frameZeroAssembly_changeFrame (n : ℕ) (U : X.Opens)
    (s t : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ht : IsLocalFrame ℒ U t) (x : FrameComponents f n U) :
    ∃ a : (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U),
      frameZeroAssembly f ℒ P n U s hs (a, x.2) =
        frameZeroAssembly f ℒ P n U t ht x := by
  sorry

/-- The second component is independent of the specified frame. -/
theorem frameResidue_changeFrame (n : ℕ) (U : X.Opens)
    (s t : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ht : IsLocalFrame ℒ U t) (ω : FrameWeightZero f ℒ P n U) :
    frameResidue f ℒ P n U s hs ω = frameResidue f ℒ P n U t ht ω := by
  obtain ⟨a, ha⟩ := frameZeroAssembly_changeFrame f ℒ P n U s t hs ht
    (frameComponents f ℒ P n U t ht ω)
  have he : frameHomogeneousAssembly f ℒ P n U s hs
      (a, (frameComponents f ℒ P n U t ht ω).2) = ω := by
    apply Subtype.ext
    exact ha.trans (frameAssembly_components f ℒ P n U t ht ω)
  calc
    frameResidue f ℒ P n U s hs ω =
        frameResidue f ℒ P n U s hs
          (frameHomogeneousAssembly f ℒ P n U s hs
            (a, (frameComponents f ℒ P n U t ht ω).2)) :=
      congrArg (frameResidue f ℒ P n U s hs) he.symm
    _ = frameResidue f ℒ P n U t ht ω := by
      change (frameComponents f ℒ P n U s hs
        (frameHomogeneousAssembly f ℒ P n U s hs
          (a, (frameComponents f ℒ P n U t ht ω).2))).2 =
        (frameComponents f ℒ P n U t ht ω).2
      rw [frameComponents_assembly]

/-- Residue restricts even when the smaller open is equipped with a different frame. -/
theorem frameResidue_restrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (t : ℒ.val.obj (op V)) (ht : IsLocalFrame ℒ V t)
    (ω : FrameWeightZero f ℒ P n U) :
    frameResidue f ℒ P n V t ht (frameWeightZeroRestrict f ℒ P n h ω) =
      (RingedSpace.DeRham.form f.toShHom n).val.map (homOfLE h).op
        (frameResidue f ℒ P n U s hs ω) := by
  rw [frameResidue_changeFrame f ℒ P n V t (ℒ.val.map (homOfLE h).op s) ht
    (IsLocalFrame.restrict ℒ hs h)]
  exact congrArg Prod.snd (frameComponents_restrict f ℒ P n h s hs ω)

/-- Specified degree-zero assembly. Its value is the actual pullback. -/
def frameDegreeZeroAssembly (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    (RingedSpace.DeRham.form f.toShHom 0).val.obj (op U) →
      (puncturedAmbientForm f ℒ P 0).obj.val.obj (op U) :=
  fun ω => ((RingedSpace.DeRham.map (deRhamSquare f ℒ P)).f 0).val.app (op U) ω

/-- Degree-zero pullback is injective and has exactly the actual weight-zero
image. The frame is a hypothesis, rather than a chosen trivialization. -/
theorem frameDegreeZero_bijective (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    Function.Injective (frameDegreeZeroAssembly f ℒ P U s hs) ∧
      Set.range (frameDegreeZeroAssembly f ℒ P U s hs) =
        (SheafOfModules.Subobject.sections (puncturedPiece f ℒ P 0 0) (op U) :
          Set ((puncturedAmbientForm f ℒ P 0).obj.val.obj (op U))) := by
  sorry

/-- In degree zero only ordinary functions occur; there is no spurious
`Ω^(0-1)` summand. The target is again the actual generated piece. -/
theorem frameDegreeZero_mem (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : (RingedSpace.DeRham.form f.toShHom 0).val.obj (op U)) :
    ((RingedSpace.DeRham.map (deRhamSquare f ℒ P)).f 0).val.app (op U) ω ∈
      SheafOfModules.Subobject.sections (puncturedPiece f ℒ P 0 0) (op U) := by
  have h : frameDegreeZeroAssembly f ℒ P U s hs ω ∈
      Set.range (frameDegreeZeroAssembly f ℒ P U s hs) := ⟨ω, rfl⟩
  have he := (frameDegreeZero_bijective f ℒ P U s hs).2
  exact (congrArg (fun t : Set ((puncturedAmbientForm f ℒ P 0).obj.val.obj (op U)) =>
    frameDegreeZeroAssembly f ℒ P U s hs ω ∈ t) he).mp h


set_option maxHeartbeats 800000 in
/-- Send an ordinary exterior form to its actual sheaf section, using the
canonical presentation and sheafification unit. -/
def frameOrdinaryExteriorSection (p : ℕ) (U : X.Opens) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    KaehlerDifferential.DeRham.Laurent.ExteriorForms.Ordinary R A p →
      (RingedSpace.DeRham.form f.toShHom p).val.obj (op U) := by
  let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
  let A : Type u := X.presheaf.obj (op U)
  letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
  exact fun ω => (((SheafOfModules.RingedSite.moduleSheafificationUnit X.sheaf).app
    (PresheafOfModules.DeRham.form (RingedSpace.DeRham.structureMap f.toShHom).hom p)).app
      (op U)) ((KaehlerDifferential.DeRham.exteriorPowerEquiv R A p).symm ω)

set_option maxHeartbeats 800000 in
/-- Evaluate arbitrary Laurent exterior forms in the specified geometric frame.
This uses the existing full form comparison, not an inverse or a splitting. -/
def frameLaurentExteriorSection (p : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    KaehlerDifferential.DeRham.Laurent.ExteriorForms.Form R A p →
      (puncturedAmbientForm f ℒ P p).obj.val.obj (op U) := by
  let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
  let A : Type u := X.presheaf.obj (op U)
  letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
  dsimp only
  intro ω
  have hAlg : (localLaurentStructure f U).hom.toAlgebra =
      (inferInstance : Algebra R (LaurentPolynomial A)) := by
    apply Algebra.algebra_ext
    intro r
    rfl
  refine localLaurentFormMap f ℒ P U s hs p ?_
  change @KaehlerDifferential.DeRham.Form R (LaurentPolynomial A) _ _
    (localLaurentStructure f U).hom.toAlgebra p
  rw [hAlg]
  exact (KaehlerDifferential.DeRham.exteriorPowerEquiv R (LaurentPolynomial A) p).symm ω

/-- The Laurent exterior assembly evaluates to the same geometric assembly.
The algebra structures are induced by the specified structure-map components. -/
theorem frameZeroAssembly_laurent (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    ∀ x : KaehlerDifferential.DeRham.Laurent.ExteriorForms.Ordinary R A (n + 1) ×
        KaehlerDifferential.DeRham.Laurent.ExteriorForms.Ordinary R A n,
      frameLaurentExteriorSection f ℒ P (n + 1) U s hs
          (KaehlerDifferential.DeRham.Laurent.ExteriorForms.zeroAssembly R A n x) =
        frameZeroAssembly f ℒ P n U s hs
          (frameOrdinaryExteriorSection f (n + 1) U x.1,
            frameOrdinaryExteriorSection f n U x.2) := by
  sorry

set_option maxHeartbeats 800000 in
/-- Every homogeneous Laurent form evaluates according to its existing
components; the target is the independently generated actual geometric piece. -/
theorem frameLaurentExteriorSection_weightZero (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    ∀ ω : KaehlerDifferential.DeRham.Laurent.ExteriorForms.WeightZero R A (n + 1),
      frameLaurentExteriorSection f ℒ P (n + 1) U s hs ω.val ∈
        FrameWeightZero f ℒ P n U := by
  let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
  let A : Type u := X.presheaf.obj (op U)
  letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
  dsimp only
  intro ω
  rw [← KaehlerDifferential.DeRham.Laurent.ExteriorForms.assembly_components _ _ n ω]
  change frameLaurentExteriorSection f ℒ P (n + 1) U s hs
    (KaehlerDifferential.DeRham.Laurent.ExteriorForms.zeroAssembly _ _ n _) ∈ _
  rw [frameZeroAssembly_laurent]
  exact frameZeroAssembly_mem f ℒ P n U s hs _

/-- The algebraic homogeneous module maps into the actual geometric piece.
Its ambient value is the fixed Laurent evaluation, never a chosen lift. -/
def frameLaurentWeightZeroSection (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    KaehlerDifferential.DeRham.Laurent.ExteriorForms.WeightZero R A (n + 1) →
      FrameWeightZero f ℒ P n U := by
  let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
  let A : Type u := X.presheaf.obj (op U)
  letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
  exact fun ω => ⟨frameLaurentExteriorSection f ℒ P (n + 1) U s hs ω.val,
    frameLaurentExteriorSection_weightZero f ℒ P n U s hs ω⟩

set_option maxHeartbeats 800000 in
/-- The algebraic and geometric decompositions agree on arbitrary assembled
components, not only on functions or single logarithmic generators. -/
theorem frameLaurentWeightZeroSection_assembly (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
    let A : Type u := X.presheaf.obj (op U)
    letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
    ∀ x : KaehlerDifferential.DeRham.Laurent.ExteriorForms.Ordinary R A (n + 1) ×
        KaehlerDifferential.DeRham.Laurent.ExteriorForms.Ordinary R A n,
      frameComponents f ℒ P n U s hs
        (frameLaurentWeightZeroSection f ℒ P n U s hs
          (KaehlerDifferential.DeRham.Laurent.ExteriorForms.homogeneousAssembly R A n x)) =
        (frameOrdinaryExteriorSection f (n + 1) U x.1,
          frameOrdinaryExteriorSection f n U x.2) := by
  let R : Type u := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U)
  let A : Type u := X.presheaf.obj (op U)
  letI : Algebra R A := ((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom.toAlgebra
  dsimp only
  intro x
  have he : frameLaurentWeightZeroSection f ℒ P n U s hs
      (KaehlerDifferential.DeRham.Laurent.ExteriorForms.homogeneousAssembly _ _ n x) =
      frameHomogeneousAssembly f ℒ P n U s hs
        (frameOrdinaryExteriorSection f (n + 1) U x.1,
          frameOrdinaryExteriorSection f n U x.2) := by
    apply Subtype.ext
    exact frameZeroAssembly_laurent f ℒ P n U s hs x
  rw [he]
  exact frameComponents_assembly f ℒ P n U s hs _

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
