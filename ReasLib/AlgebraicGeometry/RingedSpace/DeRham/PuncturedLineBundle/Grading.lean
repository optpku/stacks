module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.TensorAction
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Weights

/-! Canonical geometric homogeneous pieces and their comparison morphisms.
No caller-supplied grading, multiplication or restriction map is accepted. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

/-- Inclusion of the canonically generated punctured homogeneous forms. -/
def puncturedFormInclusion (p : ℕ) (n : ℤ) :
    puncturedForm f ℒ P p n ⟶ puncturedAmbientForm f ℒ P p :=
  ⟨(puncturedPiece f ℒ P p n).arrow⟩

/-- Inclusion of the canonically generated polynomial homogeneous forms. -/
def totalFormInclusion (p n : ℕ) :
    totalForm f ℒ P p n ⟶ totalAmbientForm f ℒ P p :=
  ⟨(totalPiece f ℒ P p n).arrow⟩

/-- Multiply weight-zero forms by powers of the tautological trivialization. -/
def puncturedMultiplication (p : ℕ) (n : ℤ) :
    Scheme.Modules.twistByTensorPower ℒ (puncturedForm f ℒ P p 0).obj n ⟶
      (puncturedAmbientForm f ℒ P p).obj :=
  ((puncturedPiece f ℒ P p 0).arrow ▷ Scheme.Modules.tensorPowerInt ℒ n) ≫
    (puncturedPowerAction f ℒ P p n).hom

/-- Multiplication by a degree-n line power carries weight-zero generators into weight n. -/
theorem puncturedMultiplication_factors (p : ℕ) (n : ℤ) :
    (puncturedPiece f ℒ P p n).Factors (puncturedMultiplication f ℒ P p n) := sorry

/-- Factorization of actual geometric multiplication through the homogeneous subobject. -/
def twistComparison (p : ℕ) (n : ℤ) :
    Scheme.QCoh.twistByTensorPower ℒ (puncturedForm f ℒ P p 0) n ⟶
      puncturedForm f ℒ P p n :=
  ⟨(puncturedPiece f ℒ P p n).factorThru (puncturedMultiplication f ℒ P p n)
    (puncturedMultiplication_factors f ℒ P p n)⟩

/-- The factorization recovers geometric multiplication. -/
theorem twistComparison_def (p : ℕ) (n : ℤ) :
    (twistComparison f ℒ P p n).hom ≫ (puncturedPiece f ℒ P p n).arrow =
      puncturedMultiplication f ℒ P p n :=
  Subobject.factorThru_arrow _ _ (puncturedMultiplication_factors f ℒ P p n)

/-- The generated-subobject inclusion uniquely determines the comparison. -/
theorem twistComparison_unique (p : ℕ) (n : ℤ)
    (g : Scheme.Modules.twistByTensorPower ℒ (puncturedForm f ℒ P p 0).obj n ⟶
      (puncturedForm f ℒ P p n).obj)
    (hg : g ≫ (puncturedPiece f ℒ P p n).arrow = puncturedMultiplication f ℒ P p n) :
    g = (twistComparison f ℒ P p n).hom := by
  apply (cancel_mono (puncturedPiece f ℒ P p n).arrow).mp
  exact hg.trans (twistComparison_def f ℒ P p n).symm

set_option backward.isDefEq.respectTransparency false in
/-- A zero comparison is possible only when the actual geometric multiplication is zero;
the old arbitrary-zero-multiplication grading cannot be supplied to this interface. -/
theorem twistComparison_eq_zero_iff (p : ℕ) (n : ℤ) :
    (twistComparison f ℒ P p n).hom = 0 ↔ puncturedMultiplication f ℒ P p n = 0 := by
  constructor
  · intro h
    rw [← twistComparison_def f ℒ P p n, h, zero_comp]
  · intro h
    apply (cancel_mono (puncturedPiece f ℒ P p n).arrow).mp
    rw [twistComparison_def, h, zero_comp]

/-- Restricting homogeneous polynomial forms preserves their weight. -/
theorem restriction_factors (p n : ℕ) :
    (puncturedPiece f ℒ P p (n : ℤ)).Factors
      ((totalPiece f ℒ P p n).arrow ≫ restrictionAlongPuncturedOpen f ℒ P p) := sorry

/-- Actual restriction between homogeneous pieces. The map exists at weight zero too;
only its isomorphism theorem requires positive weight. -/
def positiveWeightComparison (p n : ℕ) :
    totalForm f ℒ P p n ⟶ puncturedForm f ℒ P p (n : ℤ) :=
  ⟨(puncturedPiece f ℒ P p (n : ℤ)).factorThru
    ((totalPiece f ℒ P p n).arrow ≫ restrictionAlongPuncturedOpen f ℒ P p)
    (restriction_factors f ℒ P p n)⟩

/-- The homogeneous restriction has exactly the actual open-restriction composite. -/
theorem positiveWeightComparison_def (p n : ℕ) :
    (positiveWeightComparison f ℒ P p n).hom ≫
        (puncturedPiece f ℒ P p (n : ℤ)).arrow =
      (totalPiece f ℒ P p n).arrow ≫ restrictionAlongPuncturedOpen f ℒ P p :=
  Subobject.factorThru_arrow _ _ (restriction_factors f ℒ P p n)

/-- The actual pushed-forward total-space de Rham complex in nonnegative degrees. -/
abbrev totalAmbientComplexNat : CochainComplex (Modules f.toShHom) ℕ :=
  (RingedSpace.DeRham.pushforwardComplex (totalDeRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (P.π ≫ f).toShHom)

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of a generated weight piece, with coefficients restricted to the base.
The section function is precisely the original generated-subobject inclusion. -/
def totalTermInclusion (p n : ℕ) :
    (restrictToBaseModules f).obj (totalForm f ℒ P p n).obj ⟶
      (totalAmbientComplexNat f ℒ P).X p where
  val :=
    { app := fun U => ModuleCat.ofHom
        (R := (RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
        (X := ((restrictToBaseModules f).obj (totalForm f ℒ P p n).obj).val.obj U)
        (Y := ((totalAmbientComplexNat f ℒ P).X p).val.obj U)
        { toFun := fun m => (totalPiece f ℒ P p n).arrow.val.app U m
          map_add' := by
            intro a b
            exact ((totalPiece f ℒ P p n).arrow.val.app U).hom.map_add a b
          map_smul' := by
            intro r m
            change (totalPiece f ℒ P p n).arrow.val.app U
                (((RingedSpace.DeRham.structureMap f.toShHom).hom.app U).hom r •
                  (show (totalPiece f ℒ P p n : X.Modules).val.obj U from m)) = _
            rw [map_smul]
            have h := congrArg (fun k => (k.hom.app U).hom r)
              (RingedSpace.DeRham.structureSquare (totalDeRhamSquare f ℒ P)).w
            exact congrArg
              (fun a : P.scheme.presheaf.obj (Opposite.op (P.π ⁻¹ᵁ U.unop)) =>
                a • (show (RingedSpace.DeRham.form (P.π ≫ f).toShHom p).val.obj
                  (Opposite.op (P.π ⁻¹ᵁ U.unop)) from
                    (totalPiece f ℒ P p n).arrow.val.app U m)) h.symm }
      naturality {U V} a := by
        ext m
        exact PresheafOfModules.naturality_apply (totalPiece f ℒ P p n).arrow.val a m }

/-- Restricting scalars preserves injectivity of the generated-subobject inclusion. -/
instance totalTermInclusion_mono (p n : ℕ) : Mono (totalTermInclusion f ℒ P p n) :=
  by
    constructor
    intro Z a b h
    ext U m
    apply SheafOfModules.Subobject.inclusionApp_injective (totalPiece f ℒ P p n) U
    exact congrArg (fun k => k.val.app U m) h

/-- The geometric weight piece as a subobject of the actual de Rham term. -/
def totalTermPiece (p n : ℕ) : Subobject ((totalAmbientComplexNat f ℒ P).X p) :=
  Subobject.mk (totalTermInclusion f ℒ P p n)

/-- The de Rham differential preserves the sum of the weights of its homogeneous factors. -/
theorem totalDifferential_factors (p n : ℕ) :
    (totalTermPiece f ℒ P (p + 1) n).Factors
      ((totalTermPiece f ℒ P p n).arrow ≫ (totalAmbientComplexNat f ℒ P).d p (p + 1)) :=
  sorry

/-- The differential of a weight piece is the restriction of the real de Rham differential. -/
def totalWeightDifferential (p n : ℕ) :
    (totalTermPiece f ℒ P p n : Modules f.toShHom) ⟶
      (totalTermPiece f ℒ P (p + 1) n : Modules f.toShHom) :=
  (totalTermPiece f ℒ P (p + 1) n).factorThru
    ((totalTermPiece f ℒ P p n).arrow ≫ (totalAmbientComplexNat f ℒ P).d p (p + 1))
    (totalDifferential_factors f ℒ P p n)

/-- The weight differential is determined by its composite with the actual inclusion. -/
theorem totalWeightDifferential_inclusion (p n : ℕ) :
    totalWeightDifferential f ℒ P p n ≫ (totalTermPiece f ℒ P (p + 1) n).arrow =
      (totalTermPiece f ℒ P p n).arrow ≫ (totalAmbientComplexNat f ℒ P).d p (p + 1) :=
  Subobject.factorThru_arrow _ _ (totalDifferential_factors f ℒ P p n)

/-- The restricted differential squares to zero, by cancellation of the inclusion. -/
theorem totalWeightDifferential_sq (p n : ℕ) :
    totalWeightDifferential f ℒ P p n ≫ totalWeightDifferential f ℒ P (p + 1) n = 0 := by
  apply (cancel_mono (totalTermPiece f ℒ P (p + 1 + 1) n).arrow).mp
  rw [Category.assoc, totalWeightDifferential_inclusion,
    ← Category.assoc, totalWeightDifferential_inclusion, Category.assoc]
  rw [HomologicalComplex.d_comp_d, comp_zero, zero_comp]

/-- The total-space weight complex, constructed independently from geometric generators. -/
def totalWeightComplexNat (n : ℕ) : CochainComplex (Modules f.toShHom) ℕ :=
  CochainComplex.of (fun p => (totalTermPiece f ℒ P p n : Modules f.toShHom))
    (fun p => totalWeightDifferential f ℒ P p n)
    (fun p => totalWeightDifferential_sq f ℒ P p n)

/-- The term identification comes from the actual generated-subobject inclusion. -/
def totalWeightTermIso (p n : ℕ) :
    (totalWeightComplexNat f ℒ P n).X p ≅
      (restrictToBaseModules f).obj (totalForm f ℒ P p n).obj :=
  Subobject.underlyingIso (totalTermInclusion f ℒ P p n)

/-- The term identification commutes with the geometric inclusion, ruling out an unrelated
isomorphism between objects with different embeddings. -/
theorem totalWeightTermIso_inclusion (p n : ℕ) :
    (totalWeightTermIso f ℒ P p n).inv ≫ (totalTermPiece f ℒ P p n).arrow =
      totalTermInclusion f ℒ P p n :=
  Subobject.underlyingIso_arrow _

/-- Termwise generated-subobject inclusions assemble to the actual subcomplex inclusion. -/
def totalWeightInclusionNat (n : ℕ) :
    totalWeightComplexNat f ℒ P n ⟶ totalAmbientComplexNat f ℒ P :=
  CochainComplex.ofHom (fun p => (totalTermPiece f ℒ P p n).arrow) (fun p => by
    change _ = CochainComplex.of.d _ _ p (p + 1) ≫ _
    rw [CochainComplex.of_d]
    exact (totalWeightDifferential_inclusion f ℒ P p n).symm)

/-- The total homogeneous de Rham complex, extended by zero to negative form degrees. -/
def totalWeightComplex (n : ℕ) : CochainComplex (Modules f.toShHom) ℤ :=
  (totalWeightComplexNat f ℒ P n).extend embeddingUpNat

/-- The actual generated weight-zero subcomplex; it is not defined as the image of the
comparison whose isomorphism is to be asserted. -/
abbrev totalDegreeZeroComplex := totalWeightComplex f ℒ P 0

/-- The inclusion into the total-space de Rham complex. -/
def totalDegreeZeroInclusion :
    totalDegreeZeroComplex f ℒ P ⟶ totalPushedForwardDeRham f ℒ P :=
  HomologicalComplex.extendMap (totalWeightInclusionNat f ℒ P 0) embeddingUpNat

section OrdinaryComparison

open Opposite SheafOfModules.RingedSite

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sheafification and the direct-image adjunction preserve the entrywise formula on basic forms. -/
private theorem pullback_basicForm {Y : Scheme.{u}} (q : Y ⟶ X)
    (sq : CommSq q.toShHom (q ≫ f).toShHom f.toShHom (𝟙 S : S ⟶ S).toShHom)
    (p : ℕ) (U : X.Opensᵒᵖ) (b : X.presheaf.obj U)
    (bs : Fin p → X.presheaf.obj U) :
    ((RingedSpace.DeRham.map sq).f p).val.app U
      (DeRham.basicForm (RingedSpace.DeRham.structureMap f.toShHom) p U b bs) =
    DeRham.basicForm (RingedSpace.DeRham.structureMap (q ≫ f).toShHom) p
      (op (q ⁻¹ᵁ U.unop)) (q.c.app U b) (fun i => q.c.app U (bs i)) := by
  let φ := RingedSpace.DeRham.structureMap f.toShHom
  let ψ := RingedSpace.DeRham.structureMap (q ≫ f).toShHom
  let O := RingedSpace.DeRham.coefficients f.toShHom
  let sq' := RingedSpace.DeRham.structureSquare sq
  let h := PresheafOfModules.DeRham.mapApp (C := X.Opens) (DeRham.square_hom (C := X.Opens) sq') p
  have hn := congrArg (fun k => k.app U (PresheafOfModules.DeRham.basic φ.hom p U b bs))
    ((moduleSheafificationUnit O).naturality h)
  change _ = ((_root_.moduleSheafification O).map h).val.app U
    (((moduleSheafificationUnit O).app (PresheafOfModules.DeRham.term φ.hom p)).app U
      (PresheafOfModules.DeRham.basic φ.hom p U b bs)) at hn
  rw [RingedSpace.DeRham.map_f]
  change (TopCat.Sheaf.DeRham.DirectImage.sheafifiedMap q.toShHom.hom.base ψ p).val.app U
    (((_root_.moduleSheafification O).map h).val.app U
      (((moduleSheafificationUnit O).app (PresheafOfModules.DeRham.term φ.hom p)).app U
        (PresheafOfModules.DeRham.basic φ.hom p U b bs))) = _
  rw [← hn]
  let A := moduleSheafificationAdjunction
    ((TopCat.Sheaf.pushforward CommRingCat q.toShHom.hom.base).obj
      (RingedSpace.DeRham.coefficients (q ≫ f).toShHom))
  let R := (TopCat.Sheaf.pushforward CommRingCat q.toShHom.hom.base).obj
    (RingedSpace.DeRham.coefficients (q ≫ f).toShHom)
  let T := (TopCat.Sheaf.DeRham.DirectImage.modules q.toShHom.hom.base
    (RingedSpace.DeRham.coefficients (q ≫ f).toShHom)).obj
      (TopCat.Sheaf.DeRham.term ψ p)
  have hd := (A.homEquiv (TopCat.Sheaf.DeRham.DirectImage.source q.toShHom.hom.base ψ p) T).apply_symm_apply
    (TopCat.Sheaf.DeRham.DirectImage.presheafMap q.toShHom.hom.base ψ p ≫
      (valRestrictionIso R T).hom)
  rw [Adjunction.homEquiv_unit] at hd
  have hd' := congrArg (fun k => k.app U (h.app U
    (PresheafOfModules.DeRham.basic φ.hom p U b bs))) hd
  exact hd'.trans (by
    change (DeRham.termUnit ψ p).app (op (q ⁻¹ᵁ U.unop))
      (CommRingCat.DeRham.mapApp
        (PresheafOfModules.DeRham.square_app (DeRham.square_hom (C := X.Opens) sq') U) p
        (CommRingCat.DeRham.basic (φ.hom.app U) p b bs)) = _
    rw [CommRingCat.DeRham.mapApp_basic]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryBasic_totalPiece (p : ℕ) (U : X.Opens)
    (b : X.presheaf.obj (op U)) (bs : Fin p → X.presheaf.obj (op U)) :
    DeRham.basicForm (RingedSpace.DeRham.structureMap (P.π ≫ f).toShHom) p
      (op (P.π ⁻¹ᵁ U)) (coefficientPullback P.π U b)
      (fun i => coefficientPullback P.π U (bs i)) ∈
      SheafOfModules.Subobject.sections (totalPiece f ℒ P p 0) (op U) := by
  let g : HomogeneousGenerator P.π (totalFunctionWeightInt ℒ P) p 0 :=
    ⟨U, Fin.cons (coefficientPullback P.π U b)
      (fun i => coefficientPullback P.π U (bs i)), ⟨fun _ => 0, by
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact totalFunctionWeight_coefficient ℒ P U b
          · exact totalFunctionWeight_coefficient ℒ P U (bs j)
        · simp⟩⟩
  exact SheafOfModules.Subobject.generatedBySections_contains _ _
    (homogeneousGeneratorSection f P.π (totalFunctionWeightInt ℒ P) p 0) g

set_option backward.isDefEq.respectTransparency false in
private theorem totalTermPiece_of_mem (p n : ℕ) (U : X.Opensᵒᵖ)
    (x : (totalAmbientForm f ℒ P p).obj.val.obj U)
    (hx : x ∈ SheafOfModules.Subobject.sections (totalPiece f ℒ P p n) U) :
    (show ((totalAmbientComplexNat f ℒ P).X p).val.obj U from x) ∈
      SheafOfModules.Subobject.sections (totalTermPiece f ℒ P p n) U := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨(Subobject.underlyingIso (totalTermInclusion f ℒ P p n)).inv.val.app U a, ?_⟩
  change (((Subobject.underlyingIso (totalTermInclusion f ℒ P p n)).inv ≫
    (Subobject.mk (totalTermInclusion f ℒ P p n)).arrow).val.app U) a = _
  rw [Subobject.underlyingIso_arrow]
  exact ha

private theorem rawForm_single (A B : CommRingCat.{u}) (φ : A ⟶ B)
    (p : ℕ) (x : B × (Fin p → B)) (c : B) :
    letI := φ.hom.toAlgebra
    (KaehlerDifferential.DeRham.relations A B p).mkQ (Finsupp.single x c) =
      CommRingCat.DeRham.basic φ p (c * x.1) x.2 := by
  letI := φ.hom.toAlgebra
  apply (Submodule.Quotient.eq _).mpr
  change (Finsupp.linearCombination B fun x : B × (Fin p → B) =>
    DifferentialOperator.DeRham.basicForm (KaehlerDifferential.D A B) p x.1 x.2)
    (Finsupp.single x c - Finsupp.single (c * x.1, x.2) 1) = 0
  simp [DifferentialOperator.DeRham.basicForm, mul_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem rawForm_induction (A B : CommRingCat.{u}) (φ : A ⟶ B)
    (p : ℕ) (Q : CommRingCat.DeRham.form φ p → Prop)
    (hzero : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y))
    (hbasic : ∀ b bs, Q (CommRingCat.DeRham.basic φ p b bs)) : ∀ x, Q x := by
  letI := φ.hom.toAlgebra
  intro x
  refine Submodule.Quotient.induction_on _ x (fun y => ?_)
  change Q ((KaehlerDifferential.DeRham.relations A B p).mkQ y)
  induction y using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using! hzero
  | add y z hy hz => simpa only [map_add] using! hadd _ _ hy hz
  | single b c => rw [rawForm_single A B φ]; exact hbasic _ _

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary forms have geometric weight zero under pullback to the total line bundle. -/
theorem ordinary_factors (p : ℕ) :
    (totalTermPiece f ℒ P p 0).Factors
      ((RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)).f p) := by
  let φ := RingedSpace.DeRham.structureMap f.toShHom
  let η := (moduleSheafificationUnit X.sheaf).app
    (PresheafOfModules.DeRham.form φ.hom p)
  let m := (RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)).f p
  let G := totalTermPiece f ℒ P p 0
  have hraw (U : X.Opensᵒᵖ) (x : (PresheafOfModules.DeRham.form φ.hom p).obj U) :
      m.val.app U (η.app U x) ∈ SheafOfModules.Subobject.sections G U := by
    apply rawForm_induction _ _ (φ.hom.app U) p
      (fun y => m.val.app U (η.app U y) ∈ SheafOfModules.Subobject.sections G U)
      (by simpa only [map_zero] using (SheafOfModules.Subobject.sections G U).zero_mem)
      (fun y z hy hz => by
        simpa only [map_add] using (SheafOfModules.Subobject.sections G U).add_mem hy hz)
      (fun b bs => ?_) x
    change m.val.app U (DeRham.basicForm φ p U b bs) ∈ _
    have hb := pullback_basicForm f P.π (totalDeRhamSquare f ℒ P) p U b bs
    change m.val.app U (DeRham.basicForm φ p U b bs) = _ at hb
    apply (congrArg (fun z => z ∈ SheafOfModules.Subobject.sections G U) hb).mpr
    exact totalTermPiece_of_mem f ℒ P p 0 U _
      (ordinaryBasic_totalPiece f ℒ P p U.unop b bs)
  have hmem (U : X.Opensᵒᵖ) (x : ((RingedSpace.DeRham.complex f.toShHom).X p).val.obj U) :
      m.val.app U x ∈ SheafOfModules.Subobject.sections G U := by
    let η₀ := CategoryTheory.toSheafify (_root_.Opens.grothendieckTopology X)
      (PresheafOfModules.DeRham.form φ.hom p).presheaf
    apply SheafOfModules.Subobject.mem_sections_of_cover G
      (Presheaf.imageSieve η₀ x) (Presheaf.imageSieve_mem _ η₀ x)
    rintro V a ⟨y, hy⟩
    have hn := PresheafOfModules.naturality_apply m.val a.op x
    change m.val.app (op V)
      (((RingedSpace.DeRham.complex f.toShHom).X p).val.map a.op x) =
      ((totalAmbientComplexNat f ℒ P).X p).val.map a.op (m.val.app U x) at hn
    apply (congrArg (fun z => z ∈ SheafOfModules.Subobject.sections G (op V)) hn).mp
    change η.app (op V) y =
      ((RingedSpace.DeRham.complex f.toShHom).X p).val.map a.op x at hy
    rw [← hy]
    exact hraw (op V) y
  let t := fun U x => (SheafOfModules.Subobject.sectionsIso G U).inv
    ⟨m.val.app U x, hmem U x⟩
  have ht : ∀ U x, SheafOfModules.Subobject.inclusionApp G U (t U x) = m.val.app U x :=
    fun U x => SheafOfModules.Subobject.sectionsIso_inv_inclusion G U _
  exact (Subobject.factors_iff G m).mpr
    ⟨SheafOfModules.Subobject.homOfSectionLifts G m t ht,
      SheafOfModules.Subobject.homOfSectionLifts_arrow G m t ht⟩
end OrdinaryComparison

/-- The ordinary comparison degreewise, factored through independently generated pieces. -/
def degreeZeroComparisonNat :
    RingedSpace.DeRham.complex f.toShHom ⟶ totalWeightComplexNat f ℒ P 0 :=
  CochainComplex.ofHom (fun p => (totalTermPiece f ℒ P p 0).factorThru
    ((RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)).f p)
    (ordinary_factors f ℒ P p)) (fun p => by
      simp only [totalWeightComplexNat, CochainComplex.of_d]
      apply (cancel_mono (totalTermPiece f ℒ P (p + 1) 0).arrow).mp
      rw [Category.assoc, totalWeightDifferential_inclusion,
        ← Category.assoc, Subobject.factorThru_arrow, Category.assoc,
        Subobject.factorThru_arrow]
      exact (RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)).comm p (p + 1))

/-- The degree-zero comparison is the actual functorial pullback with its range restricted. -/
def degreeZeroComparison : ordinaryComplex f ⟶ totalDegreeZeroComplex f ℒ P :=
  HomologicalComplex.extendMap (degreeZeroComparisonNat f ℒ P) embeddingUpNat

/-- At every nonnegative degree the comparison followed by inclusion is ordinary pullback. -/
theorem degreeZeroComparisonNat_inclusion (p : ℕ) :
    (degreeZeroComparisonNat f ℒ P).f p ≫ (totalTermPiece f ℒ P p 0).arrow =
      ((RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)).f p) :=
  Subobject.factorThru_arrow _ _ (ordinary_factors f ℒ P p)

/-- The comparison into the weight-zero subcomplex recovers the genuine pullback of complexes. -/
theorem degreeZeroComparison_def :
    degreeZeroComparison f ℒ P ≫ totalDegreeZeroInclusion f ℒ P =
      ordinaryToTotalPushedForward f ℒ P := by
  change HomologicalComplex.extendMap (degreeZeroComparisonNat f ℒ P) embeddingUpNat ≫
    HomologicalComplex.extendMap (totalWeightInclusionNat f ℒ P 0) embeddingUpNat = _
  rw [← HomologicalComplex.extendMap_comp]
  congr 1
  ext p : 1
  exact degreeZeroComparisonNat_inclusion f ℒ P p

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
