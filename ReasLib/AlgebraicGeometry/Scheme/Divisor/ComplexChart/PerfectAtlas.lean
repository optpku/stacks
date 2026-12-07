module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import Mathlib.AlgebraicGeometry.Cover.Open
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GraphProducer

/-!
# Perfect representatives and the family of all model covers

The standard derived category retains an underlying complex, so its representative
and comparison need no selection from `IsPerfect`. The model sieve is the union
of all covering sieves carrying local strictly-perfect models. Perfectness is
used only to prove that this fixed sieve covers. Local models, their comparison
maps and finite-free term presentations are explicit data, with validity proofs;
none is extracted from a proposition by choice.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)

/-- The complex underlying the object in the standard localization model.
The perfectness argument is retained for compatibility; it supplies no data. -/
def representative (_hE : RingedSpace.ModuleDerived.IsPerfect E) :
    CochainComplex X.toRingedSpace.Modules ℤ :=
  E.as.obj

variable (hE : RingedSpace.ModuleDerived.IsPerfect E)

/-- In the standard localization, the underlying complex represents the object
by the identity isomorphism. -/
def representationIso : E ≅ DerivedCategory.Q.obj (representative E hE) :=
  Iso.refl _

/-- Perfectness is independent of the complex representing the derived object
(Stacks, Tag 08CN (2)). This property is not a source of representative data. -/
theorem representative_perfect :
    RingedSpace.CochainComplex.IsPerfect (representative E hE) :=
  hE.of_representation (representationIso E hE)

/-- All covering sieves whose arrows admit local strictly-perfect models of
this fixed representative. Membership asserts validity and selects no model. -/
def modelSieves : Set (Sieve (⊤ : X.Opens)) :=
  {S | ∃ T : (Opens.grothendieckTopology X).Cover (⊤ : X.Opens),
    (∀ i : T.Arrow, SheafOfModules.CochainComplex.hasStrictlyPerfectModel
      ((SheafOfModules.CochainComplex.localizedRestrictionComplex
        (R := X.toRingedSpace.ringCatSheaf) i.Y).obj (representative E hE))) ∧
      (T : Sieve (⊤ : X.Opens)) = S}

/-- The union of all valid model covering sieves. Its underlying sieve is a
fixed union, and perfectness enters only its Prop-valued covering certificate. -/
def modelSieve : (Opens.grothendieckTopology X).Cover (⊤ : X.Opens) :=
  ⟨sSup (modelSieves E hE), by
    obtain ⟨T, hT⟩ := representative_perfect E hE ⊤
    exact (Opens.grothendieckTopology X).superset_covering
      (le_sSup ⟨T, hT, rfl⟩) T.condition⟩

/-- Each arrow in the union has a local model, since it belongs to one of the
valid sieves. This existence theorem is never used to select model data. -/
theorem model_exists (i : (modelSieve E hE).Arrow) :
    SheafOfModules.CochainComplex.hasStrictlyPerfectModel
      ((SheafOfModules.CochainComplex.localizedRestrictionComplex
        (R := X.toRingedSpace.ringCatSheaf) i.Y).obj (representative E hE)) := by
  obtain ⟨S, ⟨T, hT, rfl⟩, hi⟩ := (Sieve.sSup_apply i.f).mp i.hf
  exact hT ⟨i.Y, i.f, hi⟩

/-- Specified local complex and comparison map, together with their defining
validity properties. This is data, rather than a choice from `model_exists`. -/
structure LocalModel (U : X.Opens) where
  complex : CochainComplex (SheafOfModules (X.toRingedSpace.ringCatSheaf.over U)) ℤ
  comparison : complex ⟶
    (SheafOfModules.CochainComplex.localizedRestrictionComplex
      (R := X.toRingedSpace.ringCatSheaf) U).obj (representative E hE)
  strictlyPerfect : SheafOfModules.CochainComplex.IsStrictlyPerfect complex
  quasiIso :
    letI := SheafOfModules.CochainComplex.moduleCategoryWithHomology
      (X.toRingedSpace.ringCatSheaf.over U)
    QuasiIso comparison

/-- The explicit local-model input is available on every model open. This
Prop-valued statement packages witnesses without choosing a public model. -/
theorem localModel_nonempty (i : (modelSieve E hE).Arrow) :
    Nonempty (LocalModel E hE i.Y) := by
  obtain ⟨K, f, hK, hf⟩ := model_exists E hE i
  exact ⟨⟨K, f, hK, hf⟩⟩

variable (i : (modelSieve E hE).Arrow) (M : LocalModel E hE i.Y)

/-- The specified local complex. -/
def model := M.complex

/-- The specified quasi-isomorphism to the restricted representative. -/
def modelMap : model E hE i M ⟶
    (SheafOfModules.CochainComplex.localizedRestrictionComplex
      (R := X.toRingedSpace.ringCatSheaf) i.Y).obj (representative E hE) :=
  M.comparison

/-- Strict perfectness is a validity field of the specified local model. -/
theorem model_strictlyPerfect :
    SheafOfModules.CochainComplex.IsStrictlyPerfect (model E hE i M) :=
  M.strictlyPerfect

/-- The specified comparison is a quasi-isomorphism. -/
theorem modelMap_quasiIso :
    letI := SheafOfModules.CochainComplex.moduleCategoryWithHomology
      (X.toRingedSpace.ringCatSheaf.over i.Y)
    QuasiIso (modelMap E hE i M) :=
  M.quasiIso

/-- The specified model is bounded by its strict-perfectness certificate. -/
theorem model_bounded : CochainComplex.bounded _ (model E hE i M) :=
  (model_strictlyPerfect E hE i M).1

/-- A specified finite-free ambient module, its basis identification and the
splitting maps for one term. No basis or retraction is selected from a Prop. -/
structure TermPresentation (n : ℤ) where
  ambient : SheafOfModules (X.toRingedSpace.ringCatSheaf.over i.Y)
  index : Type u
  index_finite : Finite index
  iso : ambient ≅ SheafOfModules.free index
  retraction : Retract ((model E hE i M).X n) ambient

/-- Strict perfectness guarantees the availability of a term presentation.
The existential witnesses are eliminated only into this Prop-valued result. -/
theorem termPresentation_nonempty (n : ℤ) : Nonempty (TermPresentation E hE i M n) := by
  obtain ⟨F, hF, ⟨r⟩⟩ := (model_strictlyPerfect E hE i M).2 n
  obtain ⟨I, hI, ⟨e⟩⟩ := hF.exists_iso_free
  exact ⟨⟨F, I, hI, e, r⟩⟩

variable (n : ℤ) (P : TermPresentation E hE i M n)

/-- The specified finite-free ambient module. -/
def termAmbient := P.ambient

/-- The displayed finite basis certifies finite freeness of the ambient. -/
theorem termAmbient_finiteFree : SheafOfModules.IsFiniteFree (termAmbient E hE i M n P) :=
  ⟨⟨P.index, P.index_finite, ⟨P.iso⟩⟩⟩

/-- The specified splitting maps. -/
def termRetraction : Retract ((model E hE i M).X n) (termAmbient E hE i M n P) :=
  P.retraction

/-- The specified finite generator index. -/
def generatorIndex : Type u := P.index

/-- Finiteness is a validity field of the term presentation. -/
theorem generatorIndex_finite : Finite (generatorIndex E hE i M n P) := P.index_finite

/-- The specified identification with the standard finite free sheaf. -/
def termAmbientIso :
    termAmbient E hE i M n P ≅ SheafOfModules.free (generatorIndex E hE i M n P) :=
  P.iso

/-- The term is a retract of its specified standard finite free sheaf. -/
def finiteFreeRetraction :
    Retract ((model E hE i M).X n) (SheafOfModules.free (generatorIndex E hE i M n P)) :=
  (termRetraction E hE i M n P).trans (Retract.ofIso (termAmbientIso E hE i M n P))

/-- The specified inclusion followed by retraction recovers the term. -/
theorem finiteFreeRetraction_split :
    (finiteFreeRetraction E hE i M n P).i ≫ (finiteFreeRetraction E hE i M n P).r = 𝟙 _ :=
  (finiteFreeRetraction E hE i M n P).retract

/-- The actual projector defined by the specified splitting maps. -/
def termProjector :
    (SheafOfModules.free (R := X.toRingedSpace.ringCatSheaf.over i.Y)
      (generatorIndex E hE i M n P)) ⟶
    SheafOfModules.free (R := X.toRingedSpace.ringCatSheaf.over i.Y)
      (generatorIndex E hE i M n P) :=
  (finiteFreeRetraction E hE i M n P).r ≫ (finiteFreeRetraction E hE i M n P).i

/-- The projector is idempotent by the specified splitting equation. -/
theorem termProjector_idempotent :
    termProjector E hE i M n P ≫ termProjector E hE i M n P =
      termProjector E hE i M n P := by
  simp [termProjector, Category.assoc]

/-- Every point belongs to an actual member of the input model sieve. -/
theorem modelSieve_covers (x : X) : ∃ i : (modelSieve E hE).Arrow, x ∈ i.Y := by
  obtain ⟨U, f, hf, hx⟩ := (modelSieve E hE).condition x (by trivial)
  exact ⟨⟨U, f, hf⟩, hx⟩

/-- The actual scheme open cover, with no caller-supplied coordinate chart. -/
def openCover : X.OpenCover :=
  Scheme.Cover.mkOfCovers ((modelSieve E hE).Arrow)
    (fun i => Scheme.Opens.toScheme (X := X) i.Y) (fun i => Scheme.Opens.ι (X := X) i.Y)
    (by
      intro x
      obtain ⟨i, hi⟩ := modelSieve_covers E hE x
      exact ⟨i, ⟨x, hi⟩, rfl⟩)

/-- The open-cover member is the actual open in the input sieve. -/
theorem openCover_obj (i : (modelSieve E hE).Arrow) :
    (openCover E hE).X i = Scheme.Opens.toScheme (X := X) i.Y := rfl

/-- The open-cover map is the ordinary open immersion. -/
theorem openCover_map (i : (modelSieve E hE).Arrow) :
    (openCover E hE).f i = Scheme.Opens.ι (X := X) i.Y := rfl

variable {Y : Scheme.{u}} (p : Y ⟶ X)

/-- The original model cover pulled back along the specified map `p`. -/
def pullbackCover : Y.OpenCover :=
  Scheme.Cover.mkOfCovers ((modelSieve E hE).Arrow)
    (fun i => (p ⁻¹ᵁ i.Y : Y.Opens).toScheme) (fun i => (p ⁻¹ᵁ i.Y : Y.Opens).ι)
    (by
      intro y
      obtain ⟨i, hi⟩ := modelSieve_covers E hE (p y)
      exact ⟨i, ⟨y, hi⟩, rfl⟩)

/-- The pullback cover uses precisely the inverse-image open and its inclusion. -/
theorem pullbackCover_map (i : (modelSieve E hE).Arrow) :
    (pullbackCover E hE p).f i = (p ⁻¹ᵁ i.Y : Y.Opens).ι := rfl

/-- The specified map on one pulled-back open cover member. -/
def pullbackMap (i : (modelSieve E hE).Arrow) :
    (pullbackCover E hE p).X i ⟶ (openCover E hE).X i :=
  p.resLE i.Y (p ⁻¹ᵁ i.Y) le_rfl

/-- The actual restriction map commutes with the maps to the original base. -/
theorem pullbackMap_over (i : (modelSieve E hE).Arrow) :
    pullbackMap E hE p i ≫ (openCover E hE).f i =
      (pullbackCover E hE p).f i ≫ p := by
  exact Scheme.Hom.resLE_comp_ι _ _

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
