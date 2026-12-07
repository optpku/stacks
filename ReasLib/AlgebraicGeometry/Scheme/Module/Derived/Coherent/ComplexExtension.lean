module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Functor

/-!
# Closing termwise submodules under the differential

The image of `Hⁱ ⊕ Hⁱ⁻¹ → Kⁱ` adds the previous differential image to `Hⁱ`.
Since consecutive differentials vanish, one such step already gives a subcomplex.
For `K = j_* F`, this is the differential-closure step of Stacks, Tag 0G48.
The termwise submodules are inputs: this file does not select them from an
unproved finite-type extension theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe v u

namespace AlgebraicGeometry.Scheme.DerivedCoh.ComplexExtension

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : CochainComplex C ℤ) (H : ∀ i, Subobject (K.X i))

/-- The sum of the seed inclusion and the preceding differential image. -/
def seedMap (i : ℤ) : (H i : C) ⊞ (H (i - 1) : C) ⟶ K.X i :=
  biprod.desc (H i).arrow ((H (i - 1)).arrow ≫ K.d (i - 1) i)

/-- Each enlarged term is the actual image of the specified sum map. -/
abbrev term (i : ℤ) : C := Abelian.image (seedMap K H i)

/-- The inclusion of the enlarged term into the original term. -/
abbrev inclusionAt (i : ℤ) : term K H i ⟶ K.X i :=
  Abelian.image.ι (seedMap K H i)

/-- The original seed factors through its enlargement. -/
def seedToTerm (i : ℤ) : (H i : C) ⟶ term K H i :=
  biprod.inl ≫ Abelian.factorThruImage (seedMap K H i)

@[reassoc (attr := simp)]
theorem seedToTerm_inclusionAt (i : ℤ) :
    seedToTerm K H i ≫ inclusionAt K H i = (H i).arrow := by
  change (biprod.inl ≫ Abelian.factorThruImage (seedMap K H i)) ≫
    Abelian.image.ι (seedMap K H i) = _
  rw [Category.assoc, Abelian.image.fac]
  exact biprod.inl_desc _ _

/-- The differential on the sum presentations uses the current seed in the
second summand of the next presentation. -/
def seedShift (i : ℤ) :
    (H i : C) ⊞ (H (i - 1) : C) ⟶ (H (i + 1) : C) ⊞ (H (i + 1 - 1) : C) :=
  biprod.fst ≫ eqToHom (congrArg (fun n : ℤ => (H n : C)) (by omega)) ≫ biprod.inr

/-- The preceding differential image contributes zero to the next differential. -/
theorem seedShift_comm (i : ℤ) :
    seedShift K H i ≫ seedMap K H (i + 1) = seedMap K H i ≫ K.d i (i + 1) := by
  have he (j : ℤ) (h : i = j) :
      eqToHom (congrArg (fun n : ℤ => (H n : C)) h) ≫
          (H j).arrow ≫ K.d j (i + 1) = (H i).arrow ≫ K.d i (i + 1) := by
    subst j
    simp
  dsimp [seedShift, seedMap]
  ext
  · simpa only [Category.assoc, biprod.inl_fst_assoc, Category.id_comp,
      biprod.inr_desc, biprod.inl_desc_assoc] using he (i + 1 - 1) (by omega)
  · simp [Category.assoc, K.d_comp_d]

/-- The induced map on the two specified images. -/
def differential (i : ℤ) : term K H i ⟶ term K H (i + 1) :=
  Abelian.im.map (Arrow.homMk
    (f := Arrow.mk (seedMap K H i)) (g := Arrow.mk (seedMap K H (i + 1)))
    (seedShift K H i) (K.d i (i + 1))
    (seedShift_comm K H i))

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem differential_inclusionAt (i : ℤ) :
    differential K H i ≫ inclusionAt K H (i + 1) =
      inclusionAt K H i ≫ K.d i (i + 1) := by
  simp only [differential, Abelian.im_map, Arrow.homMk_right]
  exact kernel.lift_ι _ _ _

/-- Differential closure follows from the ambient square-zero identity. -/
theorem differential_comp_differential (i : ℤ) :
    differential K H i ≫ differential K H (i + 1) = 0 := by
  apply (cancel_mono (inclusionAt K H (i + 1 + 1))).mp
  simp [Category.assoc, K.d_comp_d]

/-- The cochain complex obtained by adjoining the preceding differential images. -/
def complex : CochainComplex C ℤ :=
  CochainComplex.of (term K H) (differential K H) (differential_comp_differential K H)

/-- The componentwise image inclusions form an actual morphism of complexes. -/
def inclusion : complex K H ⟶ K where
  f := inclusionAt K H
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst j
    simpa [complex] using (differential_inclusionAt K H i).symm

@[simp] theorem complex_X (i : ℤ) : (complex K H).X i = term K H i := rfl

@[simp] theorem inclusion_f (i : ℤ) : (inclusion K H).f i = inclusionAt K H i := rfl

/-- In particular, the construction is a subcomplex. -/
theorem inclusion_mono : Mono (inclusion K H) :=
  HomologicalComplex.mono_of_mono_f _ (fun i => inferInstanceAs (Mono (inclusionAt K H i)))

/-- Vanishing of the ambient term implies vanishing of the enlarged term.
Thus the construction preserves any specified finite interval of support. -/
theorem isZero_term (i : ℤ) (hi : IsZero (K.X i)) : IsZero ((complex K H).X i) := by
  change IsZero (term K H i)
  exact IsZero.of_mono (inclusionAt K H i) hi

theorem isZero_outside (a b : ℤ)
    (hK : ∀ i, i < a ∨ b < i → IsZero (K.X i)) (i : ℤ) (hi : i < a ∨ b < i) :
    IsZero ((complex K H).X i) :=
  isZero_term K H i (hK i hi)

/-- Differential closure preserves both ends of a finite support interval. -/
theorem complex_bounded (a b : ℤ)
    (hK : ∀ i, i < a ∨ b < i → IsZero (K.X i)) :
    CochainComplex.bounded C (complex K H) := by
  constructor
  · exact ⟨a, ((complex K H).isStrictlyGE_iff a).mpr
      (fun i hi => isZero_outside K H a b hK i (Or.inl hi))⟩
  · exact ⟨b, ((complex K H).isStrictlyLE_iff b).mpr
      (fun i hi => isZero_outside K H a b hK i (Or.inr hi))⟩

/-- If a functor preserves monomorphisms and the seed already covers the target,
then the specified enlarged inclusion is invertible after applying that functor. -/
theorem isIso_map_inclusionAt {D : Type*} [Category D] [Balanced D] (R : C ⥤ D)
    [R.PreservesMonomorphisms] (i : ℤ) (hi : IsIso (R.map (H i).arrow)) :
    IsIso (R.map (inclusionAt K H i)) := by
  letI := hi
  have hfac : R.map (seedToTerm K H i) ≫ R.map (inclusionAt K H i) =
      R.map (H i).arrow := by
    rw [← R.map_comp, seedToTerm_inclusionAt]
  haveI : Epi (R.map (inclusionAt K H i)) := epi_of_epi_fac hfac
  exact isIso_of_mono_of_epi _

end Abelian

section Interval

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : CochainComplex C ℤ) (a b : ℤ)

/-- Only the seed subobjects in the finite interval are input data.
The seed outside the interval is the zero subobject, including for an empty interval. -/
def intervalSeeds (H : ∀ i : Set.Icc a b, Subobject (K.X i)) (i : ℤ) : Subobject (K.X i) :=
  if hi : i ∈ Set.Icc a b then H ⟨i, hi⟩ else ⊥

@[simp] theorem intervalSeeds_inside
    (H : ∀ i : Set.Icc a b, Subobject (K.X i)) (i : Set.Icc a b) :
    intervalSeeds K a b H i = H i := by
  simp [intervalSeeds, i.property]

@[simp] theorem intervalSeeds_outside
    (H : ∀ i : Set.Icc a b, Subobject (K.X i)) (i : ℤ) (hi : i ∉ Set.Icc a b) :
    intervalSeeds K a b H i = ⊥ := by
  simp [intervalSeeds, hi]

end Interval

section Modules

variable {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
  (H : ∀ i, Subobject (K.X i))

/-- The image construction preserves finite type when its two seed terms have finite type. -/
theorem term_isFiniteType (i : ℤ)
    (hi : (H i : X.Modules).IsFiniteType)
    (hprev : (H (i - 1) : X.Modules).IsFiniteType) :
    (term K H i).IsFiniteType := by
  letI := hi
  letI := hprev
  letI : ((H i : X.Modules) ⊞ (H (i - 1) : X.Modules)).IsFiniteType :=
    CategoryTheory.ObjectProperty.prop_biprod
      (SheafOfModules.IsFiniteType.{u, u, u} : ObjectProperty X.Modules) hi hprev
  exact SheafOfModules.isFiniteType_image (seedMap K H i)

/-- Quasicoherence of the enlarged term uses only the ambient term and the two seeds. -/
theorem term_isQuasicoherent (i : ℤ) (hK : (K.X i).IsQuasicoherent)
    (hi : (H i : X.Modules).IsQuasicoherent)
    (hprev : (H (i - 1) : X.Modules).IsQuasicoherent) :
    (term K H i).IsQuasicoherent :=
  (Scheme.quasiCoherentModuleProperty X).prop_kernel _ hK
    ((Scheme.quasiCoherentModuleProperty X).prop_cokernel _
      ((Scheme.quasiCoherentModuleProperty X).prop_biprod hi hprev) hK)

/-- On a locally Noetherian scheme, finite-type quasicoherent seeds give coherent terms. -/
theorem term_isCoherent [IsLocallyNoetherian X] (i : ℤ)
    (hK : (K.X i).IsQuasicoherent)
    (hi : (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType)
    (hprev : (H (i - 1) : X.Modules).IsQuasicoherent ∧
      (H (i - 1) : X.Modules).IsFiniteType) :
    (term K H i).IsCoherent :=
  (Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
    ⟨term_isQuasicoherent K H i hK hi.1 hprev.1, term_isFiniteType K H i hi.2 hprev.2⟩

/-- A bounded complex of coherent modules built from the specified finite-type
quasicoherent seeds and their actual differential images. -/
def boundedCoherentComplex [IsLocallyNoetherian X] (a b : ℤ)
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hK : ∀ i, (K.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType) :
    CochainComplex.BoundedTermsIn (C := X.Modules) (SheafOfModules.isCoherent X.ringCatSheaf) :=
  ⟨complex K H, complex_bounded K H a b hsupport,
    fun i => term_isCoherent K H i (hK i) (hH i) (hH (i - 1))⟩

@[simp] theorem boundedCoherentComplex_obj [IsLocallyNoetherian X] (a b : ℤ)
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hK : ∀ i, (K.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType) :
    (boundedCoherentComplex K H a b hsupport hK hH).obj = complex K H := rfl

end Modules

section Restriction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  (F : CochainComplex U.Modules ℤ)

/-- The actual termwise pushforward complex, before choosing any submodules. -/
abbrev pushforwardComplex : CochainComplex X.Modules ℤ :=
  ((Modules.pushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj F

/-- The counit on actual complexes is given degreewise by the open-immersion counit. -/
def restrictPushforwardMap :
    ((Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (pushforwardComplex j F) ⟶ F where
  f i := (Modules.restrictAdjunction j).counit.app (F.X i)
  comm' i k _ := ((Modules.restrictAdjunction j).counit.naturality (F.d i k)).symm

variable (H : ∀ i, Subobject ((pushforwardComplex j F).X i))

/-- The specified map from the restricted enlarged complex to the original complex. -/
def restrictionMap :
    ((Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex (pushforwardComplex j F) H) ⟶ F :=
  ((Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (inclusion (pushforwardComplex j F) H) ≫ restrictPushforwardMap j F

@[simp] theorem restrictionMap_f (i : ℤ) :
    (restrictionMap j F H).f i =
      (Modules.restrictFunctor j).map (inclusionAt (pushforwardComplex j F) H i) ≫
        (Modules.restrictAdjunction j).counit.app (F.X i) := rfl

/-- If the seeds restrict onto the actual pushforward terms, the canonical
restriction comparison of complexes is invertible. This does not assume or select
an arbitrary isomorphism of complexes. -/
theorem isIso_restrictionMap
    (hH : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) :
    IsIso (restrictionMap j F H) := by
  letI := Modules.restrictFunctor_preservesFiniteLimits j
  haveI (i : ℤ) : IsIso ((restrictionMap j F H).f i) := by
    rw [restrictionMap_f]
    haveI : IsIso ((Modules.restrictAdjunction j).counit.app (F.X i)) := inferInstance
    exact IsIso.comp_isIso'
      (isIso_map_inclusionAt (pushforwardComplex j F) H (Modules.restrictFunctor j) i (hH i))
      (inferInstance : IsIso ((Modules.restrictAdjunction j).counit.app (F.X i)))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The actual isomorphism after restriction, as the inverse of its specified
comparison whose invertibility has been proved. -/
def restrictionIso
    (hH : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) :
    ((Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex (pushforwardComplex j F) H) ≅ F :=
  @asIso _ _ _ _ (restrictionMap j F H) (isIso_restrictionMap j F H hH)

@[simp] theorem restrictionIso_hom
    (hH : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) :
    (restrictionIso j F H hH).hom = restrictionMap j F H := rfl

end Restriction

section FiniteSeeds

variable {X U : Scheme.{u}} [IsLocallyNoetherian X]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (F : CochainComplex U.Modules ℤ) (a b : ℤ)
  (H : ∀ i : Set.Icc a b, Subobject ((pushforwardComplex j F).X i))

omit [IsLocallyNoetherian X] [IsOpenImmersion j] [QuasiCompact j] in
/-- Extending the finite family by zero preserves the two seed properties. -/
theorem intervalSeeds_properties
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType)
    (i : ℤ) :
    (intervalSeeds (pushforwardComplex j F) a b H i : X.Modules).IsQuasicoherent ∧
      (intervalSeeds (pushforwardComplex j F) a b H i : X.Modules).IsFiniteType := by
  by_cases hi : i ∈ Set.Icc a b
  · simpa only [intervalSeeds, dif_pos hi] using hH ⟨i, hi⟩
  · have hb := (Modules.mem_finiteTypeQuasiCoherentSubobjects _ ⊥).mp
      (Modules.bot_mem_finiteTypeQuasiCoherentSubobjects ((pushforwardComplex j F).X i))
    simpa only [intervalSeeds, dif_neg hi] using hb

/-- The bounded coherent extension constructed from an actual finite family of seed
submodules. Obtaining those seeds is the separate finite-type extension problem. -/
def extensionOfIntervalSeeds
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (F.X i))
    (hF : ∀ i, (F.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType) :
    CochainComplex.BoundedTermsIn (C := X.Modules) (SheafOfModules.isCoherent X.ringCatSheaf) :=
  boundedCoherentComplex (pushforwardComplex j F)
    (intervalSeeds (pushforwardComplex j F) a b H) a b
    (fun i hi => (Modules.pushforward j).map_isZero (hsupport i hi))
    (fun i => by
      letI := hF i
      exact Modules.pushforward.isQuasicoherent j (F.X i))
    (intervalSeeds_properties j F a b H hH)

@[simp] theorem extensionOfIntervalSeeds_obj
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (F.X i))
    (hF : ∀ i, (F.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType) :
    (extensionOfIntervalSeeds j F a b H hsupport hF hH).obj =
      complex (pushforwardComplex j F) (intervalSeeds (pushforwardComplex j F) a b H) := rfl

omit [IsLocallyNoetherian X] [QuasiCompact j] in
/-- Outside the finite interval both sides are zero; inside it the specified seed
inclusion controls the restriction. -/
theorem intervalSeeds_restrict_isIso
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (F.X i))
    (hH : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) (i : ℤ) :
    IsIso ((Modules.restrictFunctor j).map
      (intervalSeeds (pushforwardComplex j F) a b H i).arrow) := by
  by_cases hi : i ∈ Set.Icc a b
  · rw [intervalSeeds_inside (pushforwardComplex j F) a b H ⟨i, hi⟩]
    exact hH ⟨i, hi⟩
  · rw [intervalSeeds_outside (pushforwardComplex j F) a b H i hi]
    have hout : i < a ∨ b < i := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hi
    have ht : IsZero ((pushforwardComplex j F).X i) :=
      (Modules.pushforward j).map_isZero (hsupport i hout)
    have hz : IsZero ((⊥ : Subobject ((pushforwardComplex j F).X i)) : X.Modules) :=
      IsZero.of_iso (isZero_zero X.Modules) Subobject.botCoeIsoZero
    exact ((Modules.restrictFunctor j).map_isZero hz).isIso
      ((Modules.restrictFunctor j).map_isZero ht)
      ((Modules.restrictFunctor j).map
        (⊥ : Subobject ((pushforwardComplex j F).X i)).arrow)

/-- The finite-seed construction restricts to the input complex through its canonical
inclusion and counit, with no chosen isomorphism parameter. -/
def extensionOfIntervalSeedsIso
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (F.X i))
    (hF : ∀ i, (F.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType)
    (hrestrict : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) :
    ((Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (extensionOfIntervalSeeds j F a b H hsupport hF hH).obj ≅ F :=
  restrictionIso j F (intervalSeeds (pushforwardComplex j F) a b H)
    (intervalSeeds_restrict_isIso j F a b H hsupport hrestrict)

@[simp] theorem extensionOfIntervalSeedsIso_hom_f
    (hsupport : ∀ i, i < a ∨ b < i → IsZero (F.X i))
    (hF : ∀ i, (F.X i).IsQuasicoherent)
    (hH : ∀ i, (H i : X.Modules).IsQuasicoherent ∧ (H i : X.Modules).IsFiniteType)
    (hrestrict : ∀ i, IsIso ((Modules.restrictFunctor j).map (H i).arrow)) (i : ℤ) :
    (extensionOfIntervalSeedsIso j F a b H hsupport hF hH hrestrict).hom.f i =
      (Modules.restrictFunctor j).map
        (inclusionAt (pushforwardComplex j F)
          (intervalSeeds (pushforwardComplex j F) a b H) i) ≫
        (Modules.restrictAdjunction j).counit.app (F.X i) := rfl

end FiniteSeeds

end AlgebraicGeometry.Scheme.DerivedCoh.ComplexExtension
