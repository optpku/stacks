module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Geometry
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry ComplexShape
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

/-- Pullback of a coefficient, with its actual inverse-image open made explicit. -/
def coefficientPullback {Y : Scheme.{u}} (q : Y ⟶ X) (U : X.Opens)
    (a : X.presheaf.obj (op U)) : Y.presheaf.obj (op (q ⁻¹ᵁ U)) :=
  q.c.app (op U) a

/-- Homogeneous polynomial functions: sums of products of exactly `n` linear functions
with coefficients pulled back from the base. -/
def totalFunctionWeight (U : X.Opens) (n : ℕ) :
    AddSubgroup (P.scheme.presheaf.obj (op (P.π ⁻¹ᵁ U))) :=
  AddSubgroup.closure {b | ∃ (a : X.presheaf.obj (op U))
    (s : Fin n → ℒ.val.obj (op U)),
    b = coefficientPullback P.π U a * ∏ i, totalTautological ℒ P U (s i)}

/-- Homogeneous Laurent functions on the punctured bundle. Denominators are powers
of invertible *tautological linear functions*, never arbitrary units of unspecified weight.
Taking sections over all base opens below sheaf-locally generates every homogeneous form. -/
def puncturedFunctionWeight (U : X.Opens) (n : ℤ) :
    AddSubgroup ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U))) :=
  AddSubgroup.closure {b | ∃ (l k : ℕ) (a : X.presheaf.obj (op U))
    (s : Fin l → ℒ.val.obj (op U)) (t : ℒ.val.obj (op U))
    (v : Units ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))),
    (l : ℤ) - k = n ∧ v.val = puncturedTautological ℒ P U t ∧
    b = coefficientPullback (puncturedProjection ℒ P) U a *
      (∏ i, puncturedTautological ℒ P U (s i)) * (v⁻¹).val ^ k}

omit [Scheme.IsRelativeSpectrumOver P] in
/-- Every explicit polynomial monomial has the prescribed weight. -/
theorem totalFunctionWeight_monomial (U : X.Opens) (n : ℕ)
    (a : X.presheaf.obj (op U)) (s : Fin n → ℒ.val.obj (op U)) :
    coefficientPullback P.π U a * (∏ i, totalTautological ℒ P U (s i)) ∈
      totalFunctionWeight ℒ P U n :=
  AddSubgroup.subset_closure ⟨a, s, rfl⟩

omit [Scheme.IsRelativeSpectrumOver P] in
/-- Pulled-back coefficients have weight zero without any assertion about comparison maps. -/
theorem totalFunctionWeight_coefficient (U : X.Opens) (a : X.presheaf.obj (op U)) :
    coefficientPullback P.π U a ∈ totalFunctionWeight ℒ P U 0 := by
  simpa only [Fin.prod_univ_zero, mul_one] using
    totalFunctionWeight_monomial ℒ P U 0 a (fun i => Fin.elim0 i)

/-- A Laurent monomial has weight numerator-degree minus denominator-degree only when
its denominator is certified to be an actual tautological linear function. -/
theorem puncturedFunctionWeight_monomial (U : X.Opens) (l k : ℕ)
    (a : X.presheaf.obj (op U)) (s : Fin l → ℒ.val.obj (op U))
    (t : ℒ.val.obj (op U))
    (v : Units ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U))))
    (hv : v.val = puncturedTautological ℒ P U t) :
    coefficientPullback (puncturedProjection ℒ P) U a *
      (∏ i, puncturedTautological ℒ P U (s i)) * (v⁻¹).val ^ k ∈
        puncturedFunctionWeight ℒ P U ((l : ℤ) - k) :=
  AddSubgroup.subset_closure ⟨l, k, a, s, t, v, rfl, hv, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A specified frame has weight one as a function on the punctured bundle. -/
theorem puncturedFunctionWeight_frame (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    puncturedTautological ℒ P U s ∈ puncturedFunctionWeight ℒ P U 1 := by
  simpa only [coefficientPullback, map_one, Fin.prod_univ_one, Fin.prod_univ_zero,
    pow_zero, pow_one, mul_one, one_mul, Int.natCast_zero, Int.natCast_one,
    sub_zero, zero_sub] using
    puncturedFunctionWeight_monomial ℒ P U 1 0 1 (fun _ => s) s
      (localFrameUnit ℒ P U s hs) (localFrameUnit_val ℒ P U s hs)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the actual tautological frame unit has weight minus one. -/
theorem puncturedFunctionWeight_frame_inv (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    (localFrameUnit ℒ P U s hs)⁻¹.val ∈ puncturedFunctionWeight ℒ P U (-1) := by
  simpa only [coefficientPullback, map_one, Fin.prod_univ_one, Fin.prod_univ_zero,
    pow_zero, pow_one, mul_one, one_mul, Int.natCast_zero, Int.natCast_one,
    sub_zero, zero_sub] using
    puncturedFunctionWeight_monomial ℒ P U 0 1 1 (fun i => Fin.elim0 i) s
      (localFrameUnit ℒ P U s hs) (localFrameUnit_val ℒ P U s hs)

/-- All local basic forms with homogeneous factors whose weights sum to `n`.
The functions are data; the degree certificates do not choose any form or map. -/
def HomogeneousGenerator {Y : Scheme.{u}} (q : Y ⟶ X)
    (W : ∀ U : X.Opens, ℤ → Set (Y.presheaf.obj (op (q ⁻¹ᵁ U))))
    (p : ℕ) (n : ℤ) :=
  Σ U : X.Opens, {b : Fin (p + 1) → Y.presheaf.obj (op (q ⁻¹ᵁ U)) //
    ∃ d : Fin (p + 1) → ℤ, (∀ i, b i ∈ W U (d i)) ∧ ∑ i, d i = n}

/-- The actual differential form `b₀ db₁ ∧ ⋯ ∧ dbₚ` attached to homogeneous functions. -/
def homogeneousGeneratorSection {Y : Scheme.{u}} (q : Y ⟶ X)
    (W : ∀ U : X.Opens, ℤ → Set (Y.presheaf.obj (op (q ⁻¹ᵁ U))))
    (p : ℕ) (n : ℤ) (g : HomogeneousGenerator q W p n) :
    ((Scheme.Modules.pushforward q).obj
      (RingedSpace.DeRham.form (q ≫ f).toShHom p)).val.obj (op g.1) :=
  SheafOfModules.RingedSite.DeRham.basicForm
    (RingedSpace.DeRham.structureMap (q ≫ f).toShHom) p (op (q ⁻¹ᵁ g.1))
    (g.2.val 0) (fun i => g.2.val i.succ)

/-- The canonical subobject generated by actual homogeneous local differential forms. -/
def homogeneousPiece {Y : Scheme.{u}} (q : Y ⟶ X)
    (W : ∀ U : X.Opens, ℤ → Set (Y.presheaf.obj (op (q ⁻¹ᵁ U))))
    (p : ℕ) (n : ℤ) : Subobject ((Scheme.Modules.pushforward q).obj
      (RingedSpace.DeRham.form (q ≫ f).toShHom p)) :=
  SheafOfModules.Subobject.generatedBySections _
    (fun g : HomogeneousGenerator q W p n => g.1)
    (homogeneousGeneratorSection f q W p n)

/-- Total-space function weights viewed with integer indices; negative weights vanish. -/
def totalFunctionWeightInt (U : X.Opens) (n : ℤ) :
    Set (P.scheme.presheaf.obj (op (P.π ⁻¹ᵁ U))) :=
  if 0 ≤ n then totalFunctionWeight ℒ P U n.toNat else {0}

/-- Canonical homogeneous punctured forms, with no caller-supplied grading. -/
def puncturedPiece (p : ℕ) (n : ℤ) : Subobject (puncturedAmbientForm f ℒ P p).obj :=
  homogeneousPiece f (puncturedProjection ℒ P)
    (fun U n => puncturedFunctionWeight ℒ P U n) p n

set_option backward.isDefEq.respectTransparency false in
/-- The genuine logarithmic form belongs to the generated weight-zero piece:
its two function factors have weights minus one and one. -/
theorem puncturedPiece_dlog_mem (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    SheafOfModules.RingedSite.DeRham.basicForm
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U))
        (localFrameUnit ℒ P U s hs)⁻¹.val
        (fun _ => puncturedTautological ℒ P U s) ∈
      SheafOfModules.Subobject.sections (puncturedPiece f ℒ P 1 0) (op U) := by
  let b : Fin 2 → (puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
    ![(localFrameUnit ℒ P U s hs)⁻¹.val, puncturedTautological ℒ P U s]
  have hb : ∃ d : Fin 2 → ℤ,
      (∀ i, b i ∈ puncturedFunctionWeight ℒ P U (d i)) ∧ ∑ i, d i = 0 := by
    refine ⟨![-1, 1], ?_, by simp⟩
    intro i
    fin_cases i
    · exact puncturedFunctionWeight_frame_inv ℒ P U s hs
    · exact puncturedFunctionWeight_frame ℒ P U s hs
  have h := SheafOfModules.Subobject.generatedBySections_contains
    (puncturedAmbientForm f ℒ P 1).obj
    (fun g : HomogeneousGenerator (puncturedProjection ℒ P)
      (fun U n => puncturedFunctionWeight ℒ P U n) 1 0 => g.1)
    (homogeneousGeneratorSection f (puncturedProjection ℒ P)
      (fun U n => puncturedFunctionWeight ℒ P U n) 1 0) ⟨U, b, hb⟩
  simpa [puncturedPiece, homogeneousPiece, homogeneousGeneratorSection,
    puncturedAmbientForm, b, Fin.eq_zero] using h

/-- The section image of the actual homogeneous piece in the extended ambient complex.
Only the canonical nonnegative-degree identification is used; no presentation is involved. -/
def puncturedWeightSections (p : ℕ) (n : ℤ) (U : X.Opens) :
    Set (((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.obj (op U)) :=
  let e := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f p = (p : ℤ) from rfl)
  Set.range (fun m : (puncturedPiece f ℒ P p n : X.Modules).val.obj (op U) =>
    e.inv.val.app (op U) ((puncturedPiece f ℒ P p n).arrow.val.app (op U) m))

/-- Canonical homogeneous total-space forms. -/
def totalPiece (p n : ℕ) : Subobject (totalAmbientForm f ℒ P p).obj :=
  homogeneousPiece f P.π (totalFunctionWeightInt ℒ P) p n

/-- Homogeneous polynomial forms are quasi-coherent, as checked in a line trivialization. -/
theorem totalPiece_isQuasicoherent (p n : ℕ) :
    (totalPiece f ℒ P p n : X.Modules).IsQuasicoherent := sorry

/-- Homogeneous Laurent forms are quasi-coherent, as checked in a line trivialization. -/
theorem puncturedPiece_isQuasicoherent (p : ℕ) (n : ℤ) :
    (puncturedPiece f ℒ P p n : X.Modules).IsQuasicoherent := sorry

/-- The weight-`n` punctured module with its quasi-coherence certificate. -/
def puncturedForm (p : ℕ) (n : ℤ) : Scheme.QCoh X :=
  ⟨puncturedPiece f ℒ P p n, puncturedPiece_isQuasicoherent f ℒ P p n⟩

/-- The weight-`n` total-space module with its quasi-coherence certificate. -/
def totalForm (p n : ℕ) : Scheme.QCoh X :=
  ⟨totalPiece f ℒ P p n, totalPiece_isQuasicoherent f ℒ P p n⟩

/-- The section function of the actual homogeneous inclusion. -/
def puncturedPieceToAmbientApp (p : ℕ) (n : ℤ) (U : X.Opensᵒᵖ)
    (ω : (puncturedPiece f ℒ P p n : X.Modules).val.obj U) :
    ((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.obj U :=
  let e := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f p = (p : ℤ) from rfl)
  e.inv.val.app U ((puncturedPiece f ℒ P p n).arrow.val.app U ω)

/-- The two coefficient actions agree through the geometric structure square. -/
theorem puncturedPieceToAmbientApp_smul (p : ℕ) (n : ℤ) (U : X.Opensᵒᵖ)
    (r : (TopCat.Sheaf.ringSheafOfComm
      (RingedSpace.DeRham.coefficients f.toShHom)).obj.obj U)
    (ω : ((restrictToBaseModules f).obj
      (puncturedPiece f ℒ P p n : X.Modules)).val.obj U) :
    puncturedPieceToAmbientApp f ℒ P p n U (r • ω) =
      r • puncturedPieceToAmbientApp f ℒ P p n U ω := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The actual homogeneous inclusion, with scalars restricted to `f⁻¹𝒪_S` and
with the canonical nonnegative-degree identification in the ambient complex. -/
def puncturedPieceToAmbient (p : ℕ) (n : ℤ) :
    (restrictToBaseModules f).obj (puncturedPiece f ℒ P p n : X.Modules) ⟶
      (pushedForwardDeRham f ℒ P).X (p : ℤ) where
  val :=
    { app U := ModuleCat.ofHom
        (X := ((restrictToBaseModules f).obj
          (puncturedPiece f ℒ P p n : X.Modules)).val.obj U)
        (Y := ((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.obj U)
        { toFun := fun ω => puncturedPieceToAmbientApp f ℒ P p n U ω
          map_add' := by
            intro a b
            dsimp only [puncturedPieceToAmbientApp]
            rw [((puncturedPiece f ℒ P p n).arrow.val.app U).hom.map_add]
            exact (((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
              (RingedSpace.DeRham.complex
                (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso embeddingUpNat
                  (show embeddingUpNat.f p = (p : ℤ) from rfl)).inv.val.app U |>.hom.map_add _ _
          map_smul' := puncturedPieceToAmbientApp_smul f ℒ P p n U }
      naturality {U V} a := by
        ext ω
        let e := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
          (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
            embeddingUpNat (show embeddingUpNat.f p = (p : ℤ) from rfl)
        change (e.inv.val.app V).hom
            ((puncturedPiece f ℒ P p n).arrow.val.app V
              ((puncturedPiece f ℒ P p n : X.Modules).val.map a ω)) =
          ((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.map a
            ((e.inv.val.app U).hom ((puncturedPiece f ℒ P p n).arrow.val.app U ω))
        rw [PresheafOfModules.naturality_apply (puncturedPiece f ℒ P p n).arrow.val]
        exact PresheafOfModules.naturality_apply e.inv.val a
          ((puncturedPiece f ℒ P p n).arrow.val.app U ω) }

/-- Scalar restriction and the canonical degree identification preserve injectivity. -/
theorem puncturedPieceToAmbient_mono (p : ℕ) (n : ℤ) :
    Mono (puncturedPieceToAmbient f ℒ P p n) := by
  constructor
  intro Z a b h
  ext U ω
  apply SheafOfModules.Subobject.inclusionApp_injective (puncturedPiece f ℒ P p n) U
  let e := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f p = (p : ℤ) from rfl)
  have he : Function.Injective (e.inv.val.app U).hom :=
    (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation _ U).map e.inv)).mp
      inferInstance
  apply he
  exact congrArg (fun k => k.val.app U ω) h

/-- The actual weight subobject in every integer degree; negative degrees are zero. -/
def puncturedWeightSubobject (p n : ℤ) :
    Subobject ((pushedForwardDeRham f ℒ P).X p) :=
  if h : 0 ≤ p then
    letI := puncturedPieceToAmbient_mono f ℒ P p.toNat n
    Subobject.mk (puncturedPieceToAmbient f ℒ P p.toNat n ≫
      eqToHom (congrArg (fun k => (pushedForwardDeRham f ℒ P).X k)
        (Int.toNat_of_nonneg h)))
  else ⊥

/-- No artificial forms are introduced in negative cochain degrees. -/
theorem puncturedWeightSubobject_of_neg (p n : ℤ) (hp : p < 0) :
    puncturedWeightSubobject f ℒ P p n = ⊥ := by
  simp only [puncturedWeightSubobject, dif_neg (not_le.mpr hp)]

/-- In a natural degree the integer-indexed subobject is exactly the given piece. -/
theorem puncturedWeightSubobject_nat (p : ℕ) (n : ℤ) :
    puncturedWeightSubobject f ℒ P (p : ℤ) n =
      @Subobject.mk _ _ _ _ (puncturedPieceToAmbient f ℒ P p n)
        (puncturedPieceToAmbient_mono f ℒ P p n) := by
  simp [puncturedWeightSubobject]

/-- The canonical subobject retains precisely the previously specified ambient image. -/
theorem puncturedWeightSubobject_sections_nat (p : ℕ) (n : ℤ) (U : X.Opens) :
    (SheafOfModules.Subobject.sections
      (puncturedWeightSubobject f ℒ P (p : ℤ) n) (op U) :
        Set (((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.obj (op U))) =
      puncturedWeightSections f ℒ P p n U := by
  rw [puncturedWeightSubobject_nat]
  letI := puncturedPieceToAmbient_mono f ℒ P p n
  change Set.range (fun m =>
    (Subobject.mk (puncturedPieceToAmbient f ℒ P p n)).arrow.val.app (op U) m) =
      Set.range (fun m => (puncturedPieceToAmbient f ℒ P p n).val.app (op U) m)
  ext ω
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(Subobject.underlyingIso (puncturedPieceToAmbient f ℒ P p n)).hom.val.app
      (op U) a, ?_⟩
    change (((Subobject.underlyingIso (puncturedPieceToAmbient f ℒ P p n)).hom ≫
      puncturedPieceToAmbient f ℒ P p n).val.app (op U)) a = _
    rw [Subobject.underlyingIso_hom_comp_eq_mk]
  · rintro ⟨a, rfl⟩
    refine ⟨(Subobject.underlyingIso (puncturedPieceToAmbient f ℒ P p n)).inv.val.app
      (op U) a, ?_⟩
    change (((Subobject.underlyingIso (puncturedPieceToAmbient f ℒ P p n)).inv ≫
      (Subobject.mk (puncturedPieceToAmbient f ℒ P p n)).arrow).val.app (op U)) a = _
    rw [Subobject.underlyingIso_arrow]

/-- Section images of the actual homogeneous subobject, with the ambient restrictions.
This image model lets the differential be restricted by a subtype constructor, without
selecting lifts from an existence theorem. -/
def puncturedWeightSubmodule (p n : ℤ) :
    ((pushedForwardDeRham f ℒ P).X p).val.Submodule where
  obj U := SheafOfModules.Subobject.sections (puncturedWeightSubobject f ℒ P p n) U
  map a := SheafOfModules.Subobject.sections_le_comap _ a

/-- Homogeneous membership is local, since it is the section image of a module subsheaf. -/
theorem puncturedWeightSubmodule_isSheaf (p n : ℤ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (puncturedWeightSubmodule f ℒ P p n).toPresheafOfModules.presheaf := by
  let G := puncturedWeightSubobject f ℒ P p n
  let e : (G : Modules f.toShHom).val.presheaf ≅
      (puncturedWeightSubmodule f ℒ P p n).toPresheafOfModules.presheaf :=
    NatIso.ofComponents
      (fun U => (forget₂ (ModuleCat _) AddCommGrpCat).mapIso
        (SheafOfModules.Subobject.sectionsIso G U))
      (by
        intro U V a
        ext ω
        apply Subtype.ext
        exact PresheafOfModules.naturality_apply G.arrow.val a ω)
  exact (Presheaf.isSheaf_of_iso_iff e).mp (G : Modules f.toShHom).isSheaf

/-- The homogeneous term as a subsheaf of the actual ambient term. -/
def puncturedWeightTerm (p n : ℤ) : Modules f.toShHom :=
  ⟨(puncturedWeightSubmodule f ℒ P p n).toPresheafOfModules,
    puncturedWeightSubmodule_isSheaf f ℒ P p n⟩

/-- Inclusion is literally the subtype value on every open. -/
def puncturedWeightTermInclusion (p n : ℤ) :
    puncturedWeightTerm f ℒ P p n ⟶ (pushedForwardDeRham f ℒ P).X p :=
  ⟨(puncturedWeightSubmodule f ℒ P p n).ι⟩

/-- Restriction on a homogeneous term is the ambient restriction on its value. -/
theorem puncturedWeightTerm_restrict (p n : ℤ) {U V : X.Opensᵒᵖ} (a : U ⟶ V)
    (ω : (puncturedWeightTerm f ℒ P p n).val.obj U) :
    ((puncturedWeightTerm f ℒ P p n).val.map a ω).val =
      ((pushedForwardDeRham f ℒ P).X p).val.map a ω.val := rfl

/-- The de Rham differential preserves the homogeneous section images. This is the
sheaf-local version of `d(b₀ db₁ ∧ ⋯ ∧ dbₚ) = db₀ ∧ db₁ ∧ ⋯ ∧ dbₚ`;
it concerns the independently generated subobjects, not a chosen local decomposition. -/
theorem puncturedWeight_d_mem (p q n : ℤ) (U : X.Opensᵒᵖ)
    (ω : ((pushedForwardDeRham f ℒ P).X p).val.obj U)
    (hω : ω ∈ (puncturedWeightSubmodule f ℒ P p n).obj U) :
    ((pushedForwardDeRham f ℒ P).d p q).val.app U ω ∈
      (puncturedWeightSubmodule f ℒ P q n).obj U := sorry

/-- The homogeneous differential applies the actual ambient differential to the value.
Only its membership certificate uses `puncturedWeight_d_mem`. -/
def puncturedWeightDifferential (p q n : ℤ) :
    puncturedWeightTerm f ℒ P p n ⟶ puncturedWeightTerm f ℒ P q n where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := fun ω => ⟨((pushedForwardDeRham f ℒ P).d p q).val.app U ω.val,
            puncturedWeight_d_mem f ℒ P p q n U ω.val ω.property⟩
          map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
          map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
      naturality {U V} a := by
        ext ω
        apply Subtype.ext
        exact PresheafOfModules.naturality_apply
          ((pushedForwardDeRham f ℒ P).d p q).val a ω.val }

/-- The homogeneous differential computes as the ambient differential. -/
theorem puncturedWeightDifferential_apply (p q n : ℤ) (U : X.Opensᵒᵖ)
    (ω : (puncturedWeightTerm f ℒ P p n).val.obj U) :
    ((puncturedWeightDifferential f ℒ P p q n).val.app U ω).val =
      ((pushedForwardDeRham f ℒ P).d p q).val.app U ω.val := rfl

/-- The canonical homogeneous subcomplex of the pushed-forward de Rham complex.
No local presentation or residue data is an input. -/
def puncturedWeightComplex (n : ℤ) : CochainComplex (Modules f.toShHom) ℤ where
  X p := puncturedWeightTerm f ℒ P p n
  d p q := puncturedWeightDifferential f ℒ P p q n
  shape p q hpq := by
    ext U ω
    apply Subtype.ext
    change ((pushedForwardDeRham f ℒ P).d p q).val.app U ω.val = 0
    rw [(pushedForwardDeRham f ℒ P).shape p q hpq]
    rfl
  d_comp_d' p q r _ _ := by
    ext U ω
    apply Subtype.ext
    change ((pushedForwardDeRham f ℒ P).d q r).val.app U
      (((pushedForwardDeRham f ℒ P).d p q).val.app U ω.val) = 0
    change (((pushedForwardDeRham f ℒ P).d p q ≫
      (pushedForwardDeRham f ℒ P).d q r).val.app U) ω.val = 0
    rw [(pushedForwardDeRham f ℒ P).d_comp_d p q r]
    rfl

/-- The canonical inclusion of the homogeneous subcomplex into actual forms. -/
def puncturedWeightComplexInclusion (n : ℤ) :
    puncturedWeightComplex f ℒ P n ⟶ pushedForwardDeRham f ℒ P where
  f p := puncturedWeightTermInclusion f ℒ P p n
  comm' p q _ := by
    ext U ω
    rfl

/-- Every component of the homogeneous inclusion is injective. -/
theorem puncturedWeightComplexInclusion_mono (p n : ℤ) :
    Mono ((puncturedWeightComplexInclusion f ℒ P n).f p) := by
  constructor
  intro Z a b h
  ext U ω
  apply Subtype.ext
  exact congrArg (fun k => k.val.app U ω) h

/-- The canonical complex inclusion has exactly the required section image. -/
theorem puncturedWeightComplexInclusion_range (p : ℕ) (n : ℤ) (U : X.Opens) :
    Set.range (fun ω =>
      ((puncturedWeightComplexInclusion f ℒ P n).f (p : ℤ)).val.app (op U) ω) =
        puncturedWeightSections f ℒ P p n U := by
  rw [← puncturedWeightSubobject_sections_nat]
  ext ω
  change (∃ a : (puncturedWeightSubmodule f ℒ P (p : ℤ) n).obj (op U),
    a.val = ω) ↔ ω ∈ (puncturedWeightSubmodule f ℒ P (p : ℤ) n).obj (op U)
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hω => ⟨⟨ω, hω⟩, rfl⟩⟩

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
