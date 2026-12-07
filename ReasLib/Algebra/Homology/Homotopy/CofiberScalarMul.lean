module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import ReasLib.CategoryTheory.Homology.ChainShift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy cofibers of scalar products

For a chain complex of modules, the homotopy cofiber of multiplication by a product `f * g`
is homotopy equivalent to the cofiber of a connecting map from the shifted `f`-cofiber to the
`g`-cofiber. The comparison is an explicit deformation retraction, with the connecting map,
the two chain maps, and the reverse-composite homotopy given in cone coordinates.

@stack 062A
-/

@[expose] public section

open CategoryTheory HomologicalComplex Limits

noncomputable section

universe u

namespace ChainComplex.homotopyCofiber

variable {R : Type u} [CommRing R]

section ScalarMulAlpha

local instance (priority := 10000) instHomologicalShift :
    HasShift (HomologicalComplex (ModuleCat R) (ComplexShape.down ℤ)) ℤ :=
  ChainComplex.instHasShift (C := ModuleCat R)


abbrev scalarMulCofiber (A : ChainComplex (ModuleCat R) ℤ) (r : R)
    [h : HasHomotopyCofiber (r • 𝟙 A)] [d : DecidableRel (ComplexShape.down ℤ).Rel] :
    ChainComplex (ModuleCat R) ℤ :=
  @HomologicalComplex.homotopyCofiber (ModuleCat R) (ModuleCat.moduleCategory R)
    ModuleCat.instPreadditive ℤ (ComplexShape.down ℤ) A A (r • 𝟙 A) h d

abbrev scalarMulCofiberFstX (A : ChainComplex (ModuleCat R) ℤ) (r : R)
    [h : HasHomotopyCofiber (r • 𝟙 A)] [d : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (scalarMulCofiber A r).X i ⟶ A.X j :=
  @HomologicalComplex.homotopyCofiber.fstX (ModuleCat R) (ModuleCat.moduleCategory R)
    ModuleCat.instPreadditive ℤ (ComplexShape.down ℤ) A A (r • 𝟙 A) h d i j hij

abbrev scalarMulCofiberInrX (A : ChainComplex (ModuleCat R) ℤ) (r : R)
    [h : HasHomotopyCofiber (r • 𝟙 A)] [d : DecidableRel (ComplexShape.down ℤ).Rel] (i : ℤ) :
    A.X i ⟶ (scalarMulCofiber A r).X i :=
  @HomologicalComplex.homotopyCofiber.inrX (ModuleCat R) (ModuleCat.moduleCategory R)
    ModuleCat.instPreadditive ℤ (ComplexShape.down ℤ) A A (r • 𝟙 A) h d i

@[reassoc]
lemma scalarMulCofiber_d_fstX (A : ChainComplex (ModuleCat R) ℤ) (r : R)
    [h : HasHomotopyCofiber (r • 𝟙 A)] [d : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j k : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (hjk : (ComplexShape.down ℤ).Rel j k) :
    (scalarMulCofiber A r).d i j ≫ scalarMulCofiberFstX A r j k hjk =
      -scalarMulCofiberFstX A r i j hij ≫ A.d j k :=
  @HomologicalComplex.homotopyCofiber.d_fstX (ModuleCat R) (ModuleCat.moduleCategory R)
    ModuleCat.instPreadditive ℤ (ComplexShape.down ℤ) A A (r • 𝟙 A) h d i j k hij hjk

@[reassoc]
lemma scalarMulCofiber_inrX_d (A : ChainComplex (ModuleCat R) ℤ) (r : R)
    [h : HasHomotopyCofiber (r • 𝟙 A)] [d : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j : ℤ) :
    scalarMulCofiberInrX A r i ≫ (scalarMulCofiber A r).d i j =
      A.d i j ≫ scalarMulCofiberInrX A r j :=
  @HomologicalComplex.homotopyCofiber.inrX_d (ModuleCat R) (ModuleCat.moduleCategory R)
    ModuleCat.instPreadditive ℤ (ComplexShape.down ℤ) A A (r • 𝟙 A) h d i j

/-! The connecting map used in the cone-of-a-product construction.  We use the
degree isomorphisms supplied by `ChainShift`; in particular the shift carries
the usual minus sign in its differential. -/

/-- The canonical connecting map from the shifted `f`-cone to the `g`-cone.

In degree `n` this is the first projection of the shifted cone (identified
with degree `n + 1`) followed by the right inclusion into the `g`-cone. -/
noncomputable def cofiberScalarMulAlpha (A : ChainComplex (ModuleCat R) ℤ) (f g : R)
    [hF : HasHomotopyCofiber (f • 𝟙 A)]
    [hG : HasHomotopyCofiber (g • 𝟙 A)]
    [hD : DecidableRel (ComplexShape.down ℤ).Rel] :
    (HomologicalComplex.homotopyCofiber (f • 𝟙 A))⟦(1 : ℤ)⟧ ⟶
      HomologicalComplex.homotopyCofiber (g • 𝟙 A) where
  f n := by
    exact (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
      1 n (n + 1) rfl).hom ≫
      (show (scalarMulCofiber A f).X (n + 1) ⟶ A.X n from
        scalarMulCofiberFstX A f (n + 1) n
          (by change n + 1 = n + 1; rfl)) ≫
      scalarMulCofiberInrX A g n
  comm' i j hij := by
    have hi : i = j + 1 := by
      change j + 1 = i at hij
      exact hij.symm
    subst i
    let si := ChainComplex.shiftFunctorObjXIso
      (scalarMulCofiber A f) 1 (j + 1) (j + 1 + 1) rfl
    let sj := ChainComplex.shiftFunctorObjXIso
      (scalarMulCofiber A f) 1 j (j + 1) rfl
    have hshift :
        ((scalarMulCofiber A f)⟦(1 : ℤ)⟧).d (j + 1) j ≫ sj.hom =
          si.hom ≫ (-(scalarMulCofiber A f).d (j + 1 + 1) (j + 1)) := by
      apply (cancel_epi si.inv).1
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      change
        (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
            1 (j + 1) (j + 1 + 1) rfl).inv ≫
          ((scalarMulCofiber A f)⟦(1 : ℤ)⟧).d (j + 1) j ≫ sj.hom =
          -(scalarMulCofiber A f).d (j + 1 + 1) (j + 1)
      rw [← Category.assoc, ChainComplex.shiftFunctor_obj_d]
      simp [sj]
    have h₁ : (ComplexShape.down ℤ).Rel (j + 1 + 1) (j + 1) := by
      apply ComplexShape.down_mk
      rfl
    have h₂ : (ComplexShape.down ℤ).Rel (j + 1) j := by
      apply ComplexShape.down_mk
      rfl
    simp only [Category.assoc, scalarMulCofiber_inrX_d A g]
    conv_rhs =>
      rw [← Category.assoc, hshift]
    simp only [Preadditive.neg_comp, Category.assoc]
    rw [scalarMulCofiber_d_fstX_assoc A f (j + 1 + 1) (j + 1) j h₁ h₂]
    rw [← scalarMulCofiber_inrX_d A g]
    simp only [Category.assoc, scalarMulCofiber_inrX_d A g]
    simp [si]


/-- The `fstX` differential formula for the cone of `cofiberScalarMulAlpha`. -/
@[reassoc]
lemma cofiberScalarMulAlpha_d_fstX (A : ChainComplex (ModuleCat R) ℤ) (f g : R)
    [hF : HasHomotopyCofiber (f • 𝟙 A)]
    [hG : HasHomotopyCofiber (g • 𝟙 A)]
    [hD : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j k : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (hjk : (ComplexShape.down ℤ).Rel j k) :
    HomologicalComplex.homotopyCofiber.d (cofiberScalarMulAlpha A f g) i j ≫
        HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) j k hjk =
      -HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) i j hij ≫
        (((scalarMulCofiber A f)⟦(1 : ℤ)⟧).d j k) :=
  HomologicalComplex.homotopyCofiber.d_fstX _ _ _ _ hij hjk

@[reassoc]
lemma cofiberScalarMulAlpha_d_sndX (A : ChainComplex (ModuleCat R) ℤ) (f g : R)
    [hF : HasHomotopyCofiber (f • 𝟙 A)]
    [hG : HasHomotopyCofiber (g • 𝟙 A)]
    [hD : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    HomologicalComplex.homotopyCofiber.d (cofiberScalarMulAlpha A f g) i j ≫
        HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) j =
      HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) i j hij ≫
          (cofiberScalarMulAlpha A f g).f j +
        HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) i ≫
          (scalarMulCofiber A g).d i j :=
  HomologicalComplex.homotopyCofiber.d_sndX _ _ _ hij

@[reassoc]
lemma cofiberScalarMulAlpha_inlX_d (A : ChainComplex (ModuleCat R) ℤ) (f g : R)
    [hF : HasHomotopyCofiber (f • 𝟙 A)]
    [hG : HasHomotopyCofiber (g • 𝟙 A)]
    [hD : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j k : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (hjk : (ComplexShape.down ℤ).Rel j k) :
    HomologicalComplex.homotopyCofiber.inlX (cofiberScalarMulAlpha A f g) j i hij ≫
        HomologicalComplex.homotopyCofiber.d (cofiberScalarMulAlpha A f g) i j =
      -((scalarMulCofiber A f)⟦(1 : ℤ)⟧).d j k ≫
          HomologicalComplex.homotopyCofiber.inlX (cofiberScalarMulAlpha A f g) k j hjk +
        (cofiberScalarMulAlpha A f g).f j ≫
          HomologicalComplex.homotopyCofiber.inrX (cofiberScalarMulAlpha A f g) j :=
  HomologicalComplex.homotopyCofiber.inlX_d _ _ _ _ hij hjk

@[reassoc (attr := simp)]
lemma cofiberScalarMulAlpha_inrX_d (A : ChainComplex (ModuleCat R) ℤ) (f g : R)
    [hF : HasHomotopyCofiber (f • 𝟙 A)]
    [hG : HasHomotopyCofiber (g • 𝟙 A)]
    [hD : DecidableRel (ComplexShape.down ℤ).Rel]
    (i j : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (cofiberScalarMulAlpha A f g) i ≫
        HomologicalComplex.homotopyCofiber.d (cofiberScalarMulAlpha A f g) i j =
      (scalarMulCofiber A g).d i j ≫
        HomologicalComplex.homotopyCofiber.inrX (cofiberScalarMulAlpha A f g) j :=
  HomologicalComplex.homotopyCofiber.inrX_d _ _ _

/-! Coordinate maps for the comparison between the two cofibers. -/

noncomputable def cofiberScalarMulIApp
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n : ℤ) :
    (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A)).X n ⟶
      (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).X n := by
  let h : (ComplexShape.down ℤ).Rel n (n - 1) :=
    ComplexShape.down_mk _ _ (by omega)
  let fc := HomologicalComplex.homotopyCofiber (f • 𝟙 A)
  let tiso := HomologicalComplex.homotopyCofiber.XIsoBiprod
    (cofiberScalarMulAlpha A f g) n (n - 1) h
  let siso := HomologicalComplex.homotopyCofiber.XIsoBiprod
    ((f * g) • 𝟙 A) n (n - 1) h
  let sh := ChainComplex.shiftFunctorObjXIso fc 1 (n - 1) n (by omega)
  exact siso.hom ≫ biprod.lift
    ((biprod.desc
      (-(g • HomologicalComplex.homotopyCofiber.inlX (f • 𝟙 A) (n - 1) n h))
      (-HomologicalComplex.homotopyCofiber.inrX (f • 𝟙 A) n)) ≫ sh.inv)
    (biprod.desc
      (HomologicalComplex.homotopyCofiber.inlX (g • 𝟙 A) (n - 1) n h) 0) ≫ tiso.inv

noncomputable def cofiberScalarMulPApp
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n : ℤ) :
    (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).X n ⟶
      (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A)).X n := by
  let h : (ComplexShape.down ℤ).Rel n (n - 1) :=
    ComplexShape.down_mk _ _ (by omega)
  let fc := HomologicalComplex.homotopyCofiber (f • 𝟙 A)
  let tiso := HomologicalComplex.homotopyCofiber.XIsoBiprod
    (cofiberScalarMulAlpha A f g) n (n - 1) h
  let siso := HomologicalComplex.homotopyCofiber.XIsoBiprod
    ((f * g) • 𝟙 A) n (n - 1) h
  let sh := ChainComplex.shiftFunctorObjXIso fc 1 (n - 1) n (by omega)
  exact biprod.lift
    (HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) n ≫
      HomologicalComplex.homotopyCofiber.fstX (g • 𝟙 A) n (n - 1) h)
    ((HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) n (n - 1) h ≫ sh.hom ≫
      HomologicalComplex.homotopyCofiber.sndX (f • 𝟙 A) n) ≫ (-𝟙 _) +
      (HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) n ≫
        HomologicalComplex.homotopyCofiber.sndX (g • 𝟙 A) n) ≫ (f • 𝟙 _)) ≫ siso.inv

-- Coordinate compositions must use the same transparent degree objects as the cone API.
set_option allowUnsafeReducibility true in
attribute [local reducible] HomologicalComplex.homotopyCofiber

private lemma cofiberScalarMulAlpha_f
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n : ℤ) :
    (cofiberScalarMulAlpha A f g).f n =
      (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f) 1 n (n + 1) rfl).hom ≫
        scalarMulCofiberFstX A f (n + 1) n (by change n + 1 = n + 1; rfl) ≫
          scalarMulCofiberInrX A g n := rfl

private lemma cofiberScalarMulAlpha_f_eq
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ) (h : j = i + 1) :
    (cofiberScalarMulAlpha A f g).f i =
      (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f) 1 i j h).hom ≫
        scalarMulCofiberFstX A f j i (by exact h.symm) ≫
          scalarMulCofiberInrX A g i := by
  subst j
  rfl

private lemma cofiberScalarMulIApp_eq
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n j : ℤ)
    (h : (ComplexShape.down ℤ).Rel n j) :
    cofiberScalarMulIApp A f g n =
      let fc := HomologicalComplex.homotopyCofiber (f • 𝟙 A)
      let tiso := HomologicalComplex.homotopyCofiber.XIsoBiprod
        (cofiberScalarMulAlpha A f g) n j h
      let siso := HomologicalComplex.homotopyCofiber.XIsoBiprod
        ((f * g) • 𝟙 A) n j h
      let sh := ChainComplex.shiftFunctorObjXIso fc 1 j n (by exact h.symm)
      siso.hom ≫ biprod.lift
        ((biprod.desc
          (-(g • HomologicalComplex.homotopyCofiber.inlX (f • 𝟙 A) j n h))
          (-HomologicalComplex.homotopyCofiber.inrX (f • 𝟙 A) n)) ≫ sh.inv)
        (biprod.desc (HomologicalComplex.homotopyCofiber.inlX (g • 𝟙 A) j n h) 0) ≫
        tiso.inv := by
  have hj : j = n - 1 := by
    change j + 1 = n at h
    omega
  subst j
  rfl

private lemma cofiberScalarMulPApp_eq
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n j : ℤ)
    (h : (ComplexShape.down ℤ).Rel n j) :
    cofiberScalarMulPApp A f g n =
      let fc := HomologicalComplex.homotopyCofiber (f • 𝟙 A)
      let siso := HomologicalComplex.homotopyCofiber.XIsoBiprod
        ((f * g) • 𝟙 A) n j h
      let sh := ChainComplex.shiftFunctorObjXIso fc 1 j n (by exact h.symm)
      biprod.lift
        (HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) n ≫
          HomologicalComplex.homotopyCofiber.fstX (g • 𝟙 A) n j h)
        ((HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) n j h ≫
            sh.hom ≫ HomologicalComplex.homotopyCofiber.sndX (f • 𝟙 A) n) ≫ (-𝟙 _) +
          (HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) n ≫
            HomologicalComplex.homotopyCofiber.sndX (g • 𝟙 A) n) ≫ (f • 𝟙 _)) ≫ siso.inv := by
  have hj : j = n - 1 := by
    change j + 1 = n at h
    omega
  subst j
  rfl

@[reassoc]
private lemma cofiberScalarMul_XIsoBiprod_hom_fst
    {F G : ChainComplex (ModuleCat R) ℤ} (φ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i j hij).hom ≫ biprod.fst =
      HomologicalComplex.homotopyCofiber.fstX φ i j hij := rfl

@[reassoc]
private lemma cofiberScalarMul_XIsoBiprod_hom_snd
    {F G : ChainComplex (ModuleCat R) ℤ} (φ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i j hij).hom ≫ biprod.snd =
      HomologicalComplex.homotopyCofiber.sndX φ i := by
  obtain rfl := (ComplexShape.down ℤ).next_eq' hij
  simp [HomologicalComplex.homotopyCofiber.sndX, hij]

@[reassoc]
private lemma cofiberScalarMul_XIsoBiprod_inv_fst
    {F G : ChainComplex (ModuleCat R) ℤ} (φ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i j hij).inv ≫
        HomologicalComplex.homotopyCofiber.fstX φ i j hij = biprod.fst := by
  dsimp only [HomologicalComplex.homotopyCofiber.fstX]
  simp only [Iso.inv_hom_id_assoc]

@[reassoc]
private lemma cofiberScalarMul_XIsoBiprod_inv_snd
    {F G : ChainComplex (ModuleCat R) ℤ} (φ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i j hij).inv ≫
        HomologicalComplex.homotopyCofiber.sndX φ i = biprod.snd := by
  rw [← cofiberScalarMul_XIsoBiprod_hom_snd φ i j hij, Iso.inv_hom_id_assoc]

attribute [local simp] cofiberScalarMul_XIsoBiprod_hom_fst
  cofiberScalarMul_XIsoBiprod_hom_fst_assoc cofiberScalarMul_XIsoBiprod_hom_snd
  cofiberScalarMul_XIsoBiprod_hom_snd_assoc cofiberScalarMul_XIsoBiprod_inv_fst
  cofiberScalarMul_XIsoBiprod_inv_fst_assoc cofiberScalarMul_XIsoBiprod_inv_snd
  cofiberScalarMul_XIsoBiprod_inv_snd_assoc

@[reassoc]
private lemma cofiberScalarMulAlpha_iso_hom_fst
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (cofiberScalarMulAlpha A f g) i j h).hom ≫
        biprod.fst = HomologicalComplex.homotopyCofiber.fstX (cofiberScalarMulAlpha A f g) i j h := rfl

@[reassoc]
private lemma cofiberScalarMulAlpha_iso_hom_snd
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (cofiberScalarMulAlpha A f g) i j h).hom ≫
        biprod.snd = HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) i :=
  cofiberScalarMul_XIsoBiprod_hom_snd _ i j h

@[reassoc]
private lemma cofiberScalarMulAlpha_inl_iso_inv
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel j i) :
    biprod.inl ≫
        (HomologicalComplex.homotopyCofiber.XIsoBiprod (cofiberScalarMulAlpha A f g) j i h).inv =
      HomologicalComplex.homotopyCofiber.inlX (cofiberScalarMulAlpha A f g) i j h := rfl

@[reassoc]
private lemma cofiberScalarMulAlpha_inr_iso_inv
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel j i) :
    biprod.inr ≫
        (HomologicalComplex.homotopyCofiber.XIsoBiprod (cofiberScalarMulAlpha A f g) j i h).inv =
      HomologicalComplex.homotopyCofiber.inrX (cofiberScalarMulAlpha A f g) j :=
  HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv _ i j h

attribute [local simp] cofiberScalarMulAlpha_iso_hom_fst cofiberScalarMulAlpha_iso_hom_fst_assoc
  cofiberScalarMulAlpha_iso_hom_snd cofiberScalarMulAlpha_iso_hom_snd_assoc
  cofiberScalarMulAlpha_inl_iso_inv cofiberScalarMulAlpha_inl_iso_inv_assoc
  cofiberScalarMulAlpha_inr_iso_inv cofiberScalarMulAlpha_inr_iso_inv_assoc

set_option linter.unusedSimpArgs false

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem cofiberScalarMulI_comm
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    cofiberScalarMulIApp A f g i ≫
        (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).d i j =
      (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A)).d i j ≫
        cofiberScalarMulIApp A f g j := by
  have hi : i = j + 1 := hij.symm
  subst i
  let h₁ : (ComplexShape.down ℤ).Rel (j + 1) j := by change j + 1 = j + 1; rfl
  let h₂ : (ComplexShape.down ℤ).Rel j (j - 1) := by change j - 1 + 1 = j; omega
  rw [cofiberScalarMulIApp_eq A f g (j + 1) j h₁]
  apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
    ((f * g) • 𝟙 A) (j + 1) j h₁).inv).1
  apply biprod.hom_ext'
  all_goals
    apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
      (cofiberScalarMulAlpha A f g) j (j - 1) h₂).hom).1
    apply biprod.hom_ext
  all_goals
    first
    | apply (cancel_mono
        ((ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
          1 (j - 1) j (by omega)).hom ≫
          (HomologicalComplex.homotopyCofiber.XIsoBiprod
            (f • 𝟙 A) j (j - 1) h₂).hom)).1
    | apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
        (g • 𝟙 A) j (j - 1) h₂).hom).1
  all_goals apply biprod.hom_ext
  all_goals
    simp [-ChainComplex.shiftFunctorObjXIso, cofiberScalarMulIApp, biprod.lift_eq, biprod.desc_eq, Category.assoc,
      Preadditive.add_comp, Preadditive.comp_add, smul_smul, mul_comm f g,
      HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_d_assoc,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        ((f * g) • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        (f • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        (g • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      cofiberScalarMulAlpha_inlX_d_assoc A f g (j + 1) j (j - 1) h₁ h₂,
      cofiberScalarMulAlpha_inrX_d_assoc A f g,
      ChainComplex.shiftFunctorObjXIso_inv_d_assoc (scalarMulCofiber A f)
        1 j (j - 1) (j + 1) j rfl (by omega),
      cofiberScalarMulAlpha_f, scalarMulCofiberFstX, scalarMulCofiberInrX] <;> try abel


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem cofiberScalarMulP_comm
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    cofiberScalarMulPApp A f g i ≫
        (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A)).d i j =
      (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).d i j ≫
        cofiberScalarMulPApp A f g j := by
  have hi : i = j + 1 := hij.symm
  subst i
  let h₁ : (ComplexShape.down ℤ).Rel (j + 1) j := by change j + 1 = j + 1; rfl
  let h₂ : (ComplexShape.down ℤ).Rel j (j - 1) := by change j - 1 + 1 = j; omega
  rw [cofiberScalarMulPApp_eq A f g (j + 1) j h₁]
  apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
    (cofiberScalarMulAlpha A f g) (j + 1) j h₁).inv).1
  apply biprod.hom_ext'
  all_goals
    first
    | apply (cancel_epi
        ((HomologicalComplex.homotopyCofiber.XIsoBiprod
          (f • 𝟙 A) (j + 1) j h₁).inv ≫
          (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
            1 j (j + 1) rfl).inv)).1
    | apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
        (g • 𝟙 A) (j + 1) j h₁).inv).1
  all_goals apply biprod.hom_ext'
  all_goals
    apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
      ((f * g) • 𝟙 A) j (j - 1) h₂).hom).1
    apply biprod.hom_ext
  all_goals
    simp [-ChainComplex.shiftFunctorObjXIso, cofiberScalarMulPApp, biprod.lift_eq, biprod.desc_eq, Category.assoc,
      Preadditive.add_comp, Preadditive.comp_add, smul_smul, mul_comm f g,
      HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_d_assoc,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        ((f * g) • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        (f • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        (g • 𝟙 A) (j + 1) j (j - 1) h₁ h₂,
      cofiberScalarMulAlpha_inlX_d_assoc A f g (j + 1) j (j - 1) h₁ h₂,
      cofiberScalarMulAlpha_inrX_d_assoc A f g,
      ChainComplex.shiftFunctorObjXIso_inv_d_assoc (scalarMulCofiber A f)
        1 j (j - 1) (j + 1) j rfl (by omega),
      cofiberScalarMulAlpha_f, scalarMulCofiberFstX, scalarMulCofiberInrX] <;> try abel


/-- The coordinate inclusion `i(a,b)=(-g a,-b,a,0)`. -/
noncomputable def cofiberScalarMulI (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A) ⟶
      HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g) where
  f := cofiberScalarMulIApp A f g
  comm' i j hij := cofiberScalarMulI_comm A f g i j hij

/-- The coordinate projection `p(x,y,z,w)=(z,-y+f w)`. -/
noncomputable def cofiberScalarMulP (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g) ⟶
      HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A) where
  f := cofiberScalarMulPApp A f g
  comm' i j hij := cofiberScalarMulP_comm A f g i j hij

theorem cofiberScalarMulI_comp_P (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    cofiberScalarMulI A f g ≫ cofiberScalarMulP A f g = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  let h : (ComplexShape.down ℤ).Rel n (n - 1) :=
    ComplexShape.down_mk _ _ (by omega)
  apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
    ((f * g) • 𝟙 A) n (n - 1) h).inv).1
  apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
    ((f * g) • 𝟙 A) n (n - 1) h).hom).1
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [-ChainComplex.shiftFunctorObjXIso, cofiberScalarMulI, cofiberScalarMulP, cofiberScalarMulIApp,
      cofiberScalarMulPApp, Category.assoc,
      HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv,
      HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv]


/-- The degree-one homotopy `H(x,y,z,w)=(-w,0,0,0)` for the reverse composite. -/
noncomputable def cofiberScalarMulHApp
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (i j : ℤ) :
    (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).X i ⟶
      (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).X j :=
  if h : (ComplexShape.down ℤ).Rel j i then
    -(HomologicalComplex.homotopyCofiber.sndX (cofiberScalarMulAlpha A f g) i ≫
      HomologicalComplex.homotopyCofiber.sndX (g • 𝟙 A) i ≫
      HomologicalComplex.homotopyCofiber.inlX (f • 𝟙 A) i j h ≫
      (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
        1 i j (by exact h.symm)).inv ≫
      HomologicalComplex.homotopyCofiber.inlX (cofiberScalarMulAlpha A f g) i j h)
  else 0

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The coordinate homotopy satisfies `dH + Hd = ip - id`. -/
theorem cofiberScalarMulHApp_comm
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) (n : ℤ) :
    (cofiberScalarMulP A f g ≫ cofiberScalarMulI A f g).f n =
      dNext n (cofiberScalarMulHApp A f g) +
        prevD n (cofiberScalarMulHApp A f g) +
          𝟙 ((HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)).X n) := by
  let h₀ : (ComplexShape.down ℤ).Rel n (n - 1) := by change n - 1 + 1 = n; omega
  let h₁ : (ComplexShape.down ℤ).Rel (n + 1) n := by change n + 1 = n + 1; rfl
  rw [dNext_eq _ h₀, prevD_eq _ h₁]
  apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
    (cofiberScalarMulAlpha A f g) n (n - 1) h₀).inv).1
  apply biprod.hom_ext'
  all_goals
    first
    | apply (cancel_epi
        ((HomologicalComplex.homotopyCofiber.XIsoBiprod
          (f • 𝟙 A) n (n - 1) h₀).inv ≫
          (ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
            1 (n - 1) n (by omega)).inv)).1
    | apply (cancel_epi (HomologicalComplex.homotopyCofiber.XIsoBiprod
        (g • 𝟙 A) n (n - 1) h₀).inv).1
  all_goals apply biprod.hom_ext'
  all_goals
    apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
      (cofiberScalarMulAlpha A f g) n (n - 1) h₀).hom).1
    apply biprod.hom_ext
  all_goals
    first
    | apply (cancel_mono
        ((ChainComplex.shiftFunctorObjXIso (scalarMulCofiber A f)
          1 (n - 1) n (by omega)).hom ≫
          (HomologicalComplex.homotopyCofiber.XIsoBiprod
            (f • 𝟙 A) n (n - 1) h₀).hom)).1
    | apply (cancel_mono (HomologicalComplex.homotopyCofiber.XIsoBiprod
        (g • 𝟙 A) n (n - 1) h₀).hom).1
  all_goals apply biprod.hom_ext
  all_goals
    simp [-ChainComplex.shiftFunctorObjXIso, cofiberScalarMulI, cofiberScalarMulP, cofiberScalarMulIApp,
      cofiberScalarMulPApp, cofiberScalarMulHApp,
      biprod.lift_eq, biprod.desc_eq, Category.assoc,
      Preadditive.add_comp, Preadditive.comp_add, smul_smul, mul_comm f g,
      HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv_assoc,
      HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom_assoc,
      HomologicalComplex.homotopyCofiber.inrX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
      HomologicalComplex.homotopyCofiber.inrX_d_assoc,
      HomologicalComplex.homotopyCofiber.d_sndX_assoc
        (cofiberScalarMulAlpha A f g) n (n - 1) h₀,
      HomologicalComplex.homotopyCofiber.d_sndX_assoc
        (g • 𝟙 A) n (n - 1) h₀,
      HomologicalComplex.homotopyCofiber.inlX_d_assoc
        (f • 𝟙 A) (n + 1) n (n - 1) h₁ h₀,
      cofiberScalarMulAlpha_inlX_d_assoc A f g (n + 1) n (n - 1) h₁ h₀,
      cofiberScalarMulAlpha_inrX_d_assoc A f g,
      ChainComplex.shiftFunctorObjXIso_inv_d_assoc (scalarMulCofiber A f)
        1 n (n - 1) (n + 1) n rfl (by omega),
      cofiberScalarMulAlpha_f_eq A f g (n - 1) n (by omega),
      cofiberScalarMulAlpha_f_eq A f g n (n + 1) rfl,
      scalarMulCofiberFstX, scalarMulCofiberInrX,
      ComplexShape.down_Rel] <;> try abel


/-- The explicit homotopy from the reverse composite to the identity. -/
noncomputable def cofiberScalarMulHomotopy
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    Homotopy (cofiberScalarMulP A f g ≫ cofiberScalarMulI A f g) (𝟙 _) where
  hom := cofiberScalarMulHApp A f g
  zero i j hij := dif_neg hij
  comm := cofiberScalarMulHApp_comm A f g

/-- The explicit deformation retraction onto the cofiber of multiplication by `f * g`. -/
noncomputable def cofiberScalarMulHomotopyEquiv
    (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A))
      (HomologicalComplex.homotopyCofiber (cofiberScalarMulAlpha A f g)) where
  hom := cofiberScalarMulI A f g
  inv := cofiberScalarMulP A f g
  homotopyHomInvId := Homotopy.ofEq (cofiberScalarMulI_comp_P A f g)
  homotopyInvHomId := cofiberScalarMulHomotopy A f g

end ScalarMulAlpha

/-- Lemma 15.28.9 (062A): for a chain complex `A` of `R`-modules and `f g : R`, the homotopy
cofiber of multiplication by `f * g` is homotopy equivalent to the cofiber of some map from the
degree-one shift of the `f`-cofiber to the `g`-cofiber. -/
@[stacks 062A "homotopy cofiber of a product scalar"]
theorem exists_homotopyEquiv_smul_mul (A : ChainComplex (ModuleCat R) ℤ) (f g : R) :
    ∃ α : (HomologicalComplex.homotopyCofiber (f • 𝟙 A))⟦(1 : ℤ)⟧ ⟶
        HomologicalComplex.homotopyCofiber (g • 𝟙 A),
      Nonempty
        (HomotopyEquiv
          (HomologicalComplex.homotopyCofiber ((f * g) • 𝟙 A))
          (HomologicalComplex.homotopyCofiber α)) := by
  exact ⟨cofiberScalarMulAlpha A f g, ⟨cofiberScalarMulHomotopyEquiv A f g⟩⟩

end ChainComplex.homotopyCofiber
