module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.CodimensionOneRamification
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The actual open `P¹ − {0,∞}` and its finite covers tame at both boundary DVRs. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace MultiplicativeGroupTame

variable (k : Type u) [Field k]

/-- The two-chart intersection, with its actual projective-line boundary. -/
abbrev puncture : (ProjectiveLine.scheme k).Opens :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.puncture k

abbrev space : Scheme.{u} :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.space k

def structureMap : space k ⟶ Spec (.of k) :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.structureMap k

private theorem affineZero_spec :
    ProjectiveLine.affineLineZero k ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0))) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp
  · intro j
    rw [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change 0 = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      ((MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0)) (MvPolynomial.X j))
    simp only [MvPolynomial.eval₂Hom_X', map_zero]

private theorem affineZero_unique
    (p : Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) k)))
    (hp : MvPolynomial.X (ULift.up 0) ∈ p.asIdeal) :
    p = ((ProjectiveLine.affineLineZero k ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
        (IsLocalRing.closedPoint k)) := by
  rw [affineZero_spec k]
  let ev := MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0)
  let r := Ideal.Quotient.mk p.asIdeal
  letI := p.isPrime
  have hr : r = (r.comp MvPolynomial.C).comp ev := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev]
    · intro j
      have hj : j = ULift.up 0 := Subsingleton.elim _ _
      subst j
      change r (MvPolynomial.X (ULift.up 0)) = (r.comp MvPolynomial.C) (ev _)
      simpa [ev] using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have hi : Function.Injective (r.comp MvPolynomial.C) := (r.comp MvPolynomial.C).injective
  apply PrimeSpectrum.ext
  ext f
  change f ∈ p.asIdeal ↔ ev f ∈ IsLocalRing.maximalIdeal k
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
  change r f = 0 ↔ ev f = 0
  rw [hr]
  change (r.comp MvPolynomial.C) (ev f) = 0 ↔ ev f = 0
  constructor
  · intro h
    apply hi
    simpa using h
  · intro h
    rw [h, map_zero]

private theorem chart_zero (i : Fin 2)
    (q : (ProjectiveSpace.coordinateBasicOpen (R := k) 1 i).1.toScheme) :
    MvPolynomial.X (i.succAbove 0) ∈ q.1.asHomogeneousIdeal ↔
      q.1 = ((ProjectiveLine.affineLineZero k ≫
        (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
        (ProjectiveSpace.coordinateBasicOpen (R := k) 1 i).1.ι).base
          (IsLocalRing.closedPoint k)) := by
  let g := ProjectiveSpace.CoordinateChart.iso (R := k) 1 i ≪≫
    AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)
  let z := (ProjectiveLine.affineLineZero k ≫
    (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv).base
      (IsLocalRing.closedPoint k)
  let t : HomogeneousLocalization.NumDenSameDeg (ProjectiveLine.grading k)
      (Submonoid.powers (MvPolynomial.X i)) :=
    ⟨1, ⟨MvPolynomial.X (i.succAbove 0), MvPolynomial.isHomogeneous_X k _⟩,
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X k i⟩, ⟨1, by simp⟩⟩
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := k) 1 i Equiv.ulift.symm
        (MvPolynomial.X (ULift.up 0)) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (MvPolynomial.X i))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  have hcoord (q) : MvPolynomial.X (ULift.up 0) ∈ (g.hom q).asIdeal ↔
      MvPolynomial.X (i.succAbove 0) ∈ q.1.asHomogeneousIdeal := by
    change MvPolynomial.X (ULift.up 0) ∈
      (((ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base q).asIdeal ↔ _
    simp only [ProjectiveSpace.CoordinateChart.iso, ProjectiveSpace.CoordinateChart.isoWith,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map]
    erw [Iso.inv_hom_id]
    simp only [Category.comp_id, Quiver.Hom.unop_op]
    change ProjectiveSpace.affineChartHom (R := k) 1 i Equiv.ulift.symm
      (MvPolynomial.X (ULift.up 0)) ∈
      ((Proj.basicOpenIsoSpec (ProjectiveLine.grading k) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one).hom.base q).asIdeal ↔ _
    rw [← hratio]
    exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (ProjectiveLine.grading k) q t
  have hz : g.hom z = ((ProjectiveLine.affineLineZero k ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
        (IsLocalRing.closedPoint k)) := by
    change ((ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base _) = _
    simp
  change _ ↔ q.1 = z.1
  rw [← hcoord]
  constructor
  · intro h
    apply congrArg Subtype.val
    apply g.hom.isOpenEmbedding.injective
    exact (affineZero_unique k (g.hom q) h).trans hz.symm
  · intro h
    have hq : q = z := Subtype.ext h
    rw [hq, hz, affineZero_spec k]
    change (MvPolynomial.eval₂Hom (RingHom.id k)
      (fun _ : ULift.{u} (Fin 1) ↦ 0)) (MvPolynomial.X (ULift.up 0)) ∈
        (IsLocalRing.closedPoint k).asIdeal
    simp

/-- On P¹ these are precisely the two missing rational points. -/
theorem boundary_eq : (puncture k : Set (ProjectiveLine.scheme k))ᶜ =
    {ProjectiveLine.zeroPoint k, ProjectiveLine.infinityPoint k} := by
  have hx (p : ProjectiveLine.scheme k) (hp : p ∈ ProjectiveLine.chartX k) :
      p ∉ ProjectiveLine.chartY k ↔ p = ProjectiveLine.zeroPoint k := by
    change (¬¬ ProjectiveLine.y k ∈ p.asHomogeneousIdeal) ↔ _
    simpa only [not_not, show (0 : Fin 2).succAbove 0 = 1 from rfl,
      ProjectiveLine.zeroPoint, ProjectiveLine.zeroSection] using
      chart_zero k 0 ⟨p, hp⟩
  have hy (p : ProjectiveLine.scheme k) (hp : p ∈ ProjectiveLine.chartY k) :
      p ∉ ProjectiveLine.chartX k ↔ p = ProjectiveLine.infinityPoint k := by
    change (¬¬ ProjectiveLine.x k ∈ p.asHomogeneousIdeal) ↔ _
    simpa only [not_not, show (1 : Fin 2).succAbove 0 = 0 from rfl,
      ProjectiveLine.infinityPoint, ProjectiveLine.infinitySection] using
      chart_zero k 1 ⟨p, hp⟩
  have hz : ProjectiveLine.zeroPoint k ∈ ProjectiveLine.chartX k :=
    ((ProjectiveLine.affineLineZero k ≫ (ProjectiveLine.chartXIso k).inv).base
      (IsLocalRing.closedPoint k)).property
  have hi : ProjectiveLine.infinityPoint k ∈ ProjectiveLine.chartY k :=
    ((ProjectiveLine.affineLineZero k ≫ (ProjectiveLine.chartYIso k).inv).base
      (IsLocalRing.closedPoint k)).property
  ext p
  change (¬ (p ∈ ProjectiveLine.chartX k ∧ p ∈ ProjectiveLine.chartY k)) ↔
    p = ProjectiveLine.zeroPoint k ∨ p = ProjectiveLine.infinityPoint k
  constructor
  · intro h
    have hc : p ∈ ProjectiveLine.chartX k ⊔ ProjectiveLine.chartY k := by
      rw [ProjectiveLine.charts_cover]
      trivial
    rcases hc with hp | hp
    · exact Or.inl ((hx p hp).mp (fun hY ↦ h ⟨hp, hY⟩))
    · exact Or.inr ((hy p hp).mp (fun hX ↦ h ⟨hX, hp⟩))
  · rintro (rfl | rfl)
    · exact fun hp ↦ ((hx _ hz).mpr rfl) hp.2
    · exact fun hp ↦ ((hy _ hi).mpr rfl) hp.1

private theorem puncture_nonempty : (puncture k : Set (ProjectiveLine.scheme k)).Nonempty := by
  let p : Spec (.of (LaurentPolynomial k)) :=
    ⟨⊥, Ideal.bot_prime⟩
  exact ⟨_, (AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentToOpen k p).property⟩

/-- The specified nonempty open in the integral projective line is dense. -/
theorem puncture_dense : Dense (puncture k : Set (ProjectiveLine.scheme k)) := by
  have hX : IrreducibleSpace (ProjectiveLine.chartX k).toScheme :=
    (Scheme.homeoOfIso (ProjectiveLine.chartXIso k)).irreducibleSpace_iff.mpr inferInstance
  have hY : IrreducibleSpace (ProjectiveLine.chartY k).toScheme :=
    (Scheme.homeoOfIso (ProjectiveLine.chartYIso k)).irreducibleSpace_iff.mpr inferInstance
  have hd (V : (ProjectiveLine.scheme k).Opens) (hV : IrreducibleSpace V.toScheme)
      (hle : puncture k ≤ V) : (V : Set (ProjectiveLine.scheme k)) ⊆
        closure (puncture k : Set (ProjectiveLine.scheme k)) := by
    letI := hV
    have hn : (V.ι ⁻¹' (puncture k : Set (ProjectiveLine.scheme k))).Nonempty := by
      obtain ⟨p, hp⟩ := puncture_nonempty k
      exact ⟨⟨p, hle hp⟩, hp⟩
    have hh := ((puncture k).isOpen.preimage V.ι.continuous).dense hn
    intro p hp
    have hm := mem_closure_image (V.ι.continuous.continuousAt (x := (⟨p, hp⟩ : V)))
      (hh (⟨p, hp⟩ : V))
    exact closure_mono (Set.image_preimage_subset _ _) hm
  intro p
  have hp : p ∈ ProjectiveLine.chartX k ⊔ ProjectiveLine.chartY k := by
    rw [ProjectiveLine.charts_cover]
    trivial
  rcases hp with hp | hp
  · exact hd _ hX inf_le_left hp
  · exact hd _ hY inf_le_right hp

/-- A codimension-one point in a polynomial chart has a discrete valuation stalk. -/
private theorem polynomialChart_stalk
    (U : (ProjectiveLine.scheme k).Opens)
    (e : U.toScheme ≅ Spec (CommRingCat.of (Polynomial k))) (q : U)
    (hq : Order.coheight (U.ι q) = 1) :
    ∃ h : IsDomain ((ProjectiveLine.scheme k).presheaf.stalk (U.ι q)),
      @IsDiscreteValuationRing ((ProjectiveLine.scheme k).presheaf.stalk (U.ι q))
        inferInstance h := by
  let E := (asIso (U.ι.stalkMap q)) ≪≫ (asIso (e.hom.stalkMap q)).symm ≪≫
    Spec.stalkIso (CommRingCat.of (Polynomial k)) (e.hom q)
  let er := E.commRingCatIsoToRingEquiv
  letI : IsDomain ((ProjectiveLine.scheme k).presheaf.stalk (U.ι q)) :=
    er.toMulEquiv.isDomain _
  have hp : (e.hom q).asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight, coheight_eq_of_isOpenImmersion,
      ← coheight_eq_of_isOpenImmersion U.ι, hq]
  have hn : (e.hom q).asIdeal ≠ ⊥ := by
    intro h
    rw [h, Ideal.height_bot] at hp
    exact zero_ne_one hp
  letI : IsDiscreteValuationRing (Localization.AtPrime (e.hom q).asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k) hn _
  exact ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing er.symm⟩

/-- Both boundary stalks of P¹ over a field are DVRs. -/
instance boundaryDVR : HasDVRBoundary (ProjectiveLine.scheme k) (puncture k) := by
  have hs (Z : PrimeDivisor (ProjectiveLine.scheme k)) :
      ∃ h : IsDomain ((ProjectiveLine.scheme k).presheaf.stalk Z.genericPoint),
        @IsDiscreteValuationRing ((ProjectiveLine.scheme k).presheaf.stalk Z.genericPoint)
          inferInstance h := by
    have hc : Order.coheight Z.genericPoint = 1 := by
      change Order.coheight
        ((irreducibleSetEquivPoints (α := ProjectiveLine.scheme k))
          Z.support) = 1
      rw [Order.coheight_orderIso, Z.coheight_eq_one]
    let a : ProjectiveLine.affineLine k ≅ Spec (CommRingCat.of (Polynomial k)) :=
      AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k) ≪≫
        Scheme.Spec.mapIso
          (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.op.symm
    have hz : Z.genericPoint ∈ ProjectiveLine.chartX k ⊔ ProjectiveLine.chartY k := by
      rw [ProjectiveLine.charts_cover]
      trivial
    rcases hz with hz | hz
    · exact polynomialChart_stalk k _ (ProjectiveLine.chartXIso k ≪≫ a)
        ⟨Z.genericPoint, hz⟩ hc
    · exact polynomialChart_stalk k _ (ProjectiveLine.chartYIso k ≪≫ a)
        ⟨Z.genericPoint, hz⟩ hc
  refine { boundaryStalk_domain := ?_, boundaryStalk_dvr := ?_ }
  · intro Z _
    obtain ⟨h, _⟩ := hs Z
    exact h
  · intro Z _
    obtain ⟨_, h⟩ := hs Z
    exact h

/-- The actual existing branch predicate, with neither boundary point omitted. -/
def tame : ObjectProperty (Scheme.FiniteEtale (space k)) :=
  Scheme.FiniteEtale.IsTamelyRamifiedInCodimensionOne (puncture k) (puncture_dense k)

/-- The category of actual covers, not an abstract group presentation. -/
abbrev Cover := (tame k).FullSubcategory

def inclusion : Cover k ⥤ Scheme.FiniteEtale (space k) := (tame k).ι

/-- Constants extend to a finite étale cover of all P¹, so their boundary branches
are unramified (ramification index one), hence tame. -/
theorem constants_tame (V : Scheme.FiniteEtale (Spec (.of k))) :
    tame k ((Scheme.finiteEtaleBaseChange (structureMap k)).obj V) := by
  sorry

/-- Pullback of the actual finite constant covers, bundled with its boundary property. -/
def constants : Scheme.FiniteEtale (Spec (.of k)) ⥤ Cover k :=
  (tame k).lift (Scheme.finiteEtaleBaseChange (structureMap k)) (constants_tame k)

theorem constants_forget : constants k ⋙ inclusion k =
    Scheme.finiteEtaleBaseChange (structureMap k) := rfl

theorem constants_source (V : Scheme.FiniteEtale (Spec (.of k))) :
    ((constants k).obj V).obj.left = pullback V.hom (structureMap k) := rfl

theorem constants_map (V : Scheme.FiniteEtale (Spec (.of k))) :
    ((constants k).obj V).obj.hom = pullback.snd V.hom (structureMap k) := rfl

instance connected : ConnectedSpace (space k) := by
  let f : space k ⟶ ProjectiveLine.affineLine k :=
    (ProjectiveLine.scheme k).homOfLE inf_le_left ≫ (ProjectiveLine.chartXIso k).hom
  haveI : Nonempty (space k) := by
    obtain ⟨p, hp⟩ := puncture_nonempty k
    exact ⟨⟨p, hp⟩⟩
  haveI : IrreducibleSpace (space k) := f.isOpenEmbedding.irreducibleSpace
  infer_instance

/-- Compatibility name for the canonical Laurent generator. -/
abbrev coordinateUnit : (LaurentPolynomial k)ˣ :=
  AlgebraicGeometry.MultiplicativeGroup.laurentTUnit k

abbrev laurentToProjective :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentToProjective k

abbrev laurentToProjective_range :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentToProjective_range k

abbrev laurentToOpen :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentToOpen k

/-- Compatibility name for the shared restricted projective coordinate. -/
abbrev openCoordinate : Γ(space k, ⊤)ˣ :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.coordinateUnit k

abbrev openToLaurent :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.openToLaurent k

abbrev laurentIso :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentIso k

theorem laurentIso_over : (laurentIso k).hom ≫ structureMap k =
    Spec.map (CommRingCat.ofHom (C : k →+* LaurentPolynomial k)) :=
  AlgebraicGeometry.MultiplicativeGroup.PuncturedLine.laurentIso_over k

/-- A specified geometric generic point, from the actual Laurent function field. -/
def genericPoint : GeometricPoint (space k) :=
  GeometricPoint.of (AlgebraicClosure (FractionRing (LaurentPolynomial k)))
    (Spec.map (CommRingCat.ofHom
      ((algebraMap (FractionRing (LaurentPolynomial k))
        (AlgebraicClosure (FractionRing (LaurentPolynomial k)))).comp
          (algebraMap (LaurentPolynomial k) (FractionRing (LaurentPolynomial k))))) ≫
      laurentToOpen k)

end MultiplicativeGroupTame
