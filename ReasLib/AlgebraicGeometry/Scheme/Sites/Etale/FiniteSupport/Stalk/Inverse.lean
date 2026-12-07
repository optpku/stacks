module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk.NeighborhoodShrinking

/-!
# Inverse of the finite-support stalk comparison

The explicit inverse construction and both inverse identities. The forward
comparison and neighbourhood shrinking are re-exported from
`Stalk.NeighborhoodShrinking`.
-/

@[expose] public section

open CategoryTheory hiding Over
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [fQuasiFinite : LocallyQuasiFinite f]
  [fLocallyFiniteType : LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

include fQuasiFinite fLocallyFiniteType

-- Restriction domains agree by unfolding the private open-shrinking definitions.
set_option backward.isDefEq.respectTransparency false in
/-- The twice-shrunk finite open is isomorphic to the pulled-back ambient open. -/
private def inverseFiniteToAmbientIso (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (inverseFiniteOpen f ybar x U u).toScheme ≅
      (inverseAmbientOpen f ybar x U u).toScheme := by
  let g := finiteToAmbient f ybar x U u
  let O := isoNeighborhoodOpen f ybar x U u
  let e : (g ⁻¹ᵁ O).toScheme ≅ O.toScheme :=
    @AlgebraicGeometry.Etale.rankOneIso _ _ g
    (finiteToAmbient_isFinite f ybar x U u)
    (finiteToAmbient_isEtale f ybar x U u)
  let a : (inverseAmbientOpen f ybar x U u).toScheme ⟶ O.toScheme :=
    (isoBaseChangeMap f ybar x U u ∣_ landingIsoAmbientOpen f ybar x U u) ≫
    ((sourceAmbientShrunk f ybar x U u).ι.isoImage O).inv
  let b : (inverseAmbientOpen f ybar x U u).toScheme ⟶
      (landingFiniteOpen f ybar x U u).toScheme := a ≫ e.inv ≫ (g ⁻¹ᵁ O).ι
  have hb : b ≫ g ≫ (sourceAmbientShrunk f ybar x U u).ι =
      (inverseAmbientOpen f ybar x U u).ι ≫ isoBaseChangeMap f ybar x U u := by
    dsimp only [b]
    simp only [Category.assoc]
    rw [← Category.assoc (g ⁻¹ᵁ O).ι g,
      ← morphismRestrict_ι]
    simp only [Category.assoc]
    have he : e.inv ≫ (g ∣_ O) = 𝟙 _ := e.inv_hom_id
    rw [← Category.assoc e.inv (g ∣_ O), he]
    simp only [Category.id_comp]
    dsimp only [a]
    simp only [Category.assoc]
    rw [Scheme.Hom.isoImage_inv_ι]
    exact morphismRestrict_ι (isoBaseChangeMap f ybar x U u)
      (landingIsoAmbientOpen f ybar x U u)
  have hbBase : b ≫ (landingFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom =
      (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToBase f (inverseBaseEtale f ybar x U u) ≫
          (isoBaseOpen f ybar x U u).ι := by
    have h := congrArg (fun k ↦ k ≫ baseChangeToBase f (landingBaseEtale f ybar x U u)) hb
    simpa [g, finiteToAmbient, landingFiniteToBaseChange, isoBaseChangeMap,
      isoBaseEtaleHom, baseChangeToBase, Category.assoc,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac_assoc,
      pullbackSymmetry_hom_comp_fst, pullback.map,
      pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc] using h
  let c : (inverseAmbientOpen f ybar x U u).toScheme ⟶
      pullback (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom := pullback.lift
    (b ≫ (landingFiniteOpen f ybar x U u).ι ≫
      pullback.fst (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom)
    ((inverseAmbientOpen f ybar x U u).ι ≫
      baseChangeToBase f (inverseBaseEtale f ybar x U u))
    (by
      calc
        (b ≫ (landingFiniteOpen f ybar x U u).ι ≫
            pullback.fst (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) ≫
            (U.hom ≫ f) =
          (b ≫ (landingFiniteOpen f ybar x U u).ι ≫
            pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) ≫
              (landingBaseEtale f ybar x U u).hom := by
                simp only [Category.assoc, pullback.condition]
        _ = _ := by rw [hbBase]; simp only [Category.assoc]; rfl)
  have hc : c ≫ isoPullbackMap f ybar x U u =
      b ≫ (landingFiniteOpen f ybar x U u).ι := by
    apply pullback.hom_ext
    · dsimp only [c, isoPullbackMap, pullback.map]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · dsimp only [c, isoPullbackMap, pullback.map]
      simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      simpa only [Category.assoc] using hbBase.symm
  let inverse := (inverseFiniteOpen f ybar x U u).instIsOpenImmersionι.lift
    (inverseFiniteOpen f ybar x U u).ι c (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change isoPullbackMap f ybar x U u (c z) ∈ landingFiniteOpen f ybar x U u
      rw [← Scheme.Hom.comp_apply, hc]
      exact (b z).property)
  let d : (inverseFiniteOpen f ybar x U u).toScheme ⟶
      (landingFiniteOpen f ybar x U u).toScheme :=
    isoPullbackMap f ybar x U u ∣_ landingFiniteOpen f ybar x U u
  have hd : d ≫ g ≫ (sourceAmbientShrunk f ybar x U u).ι =
      inverseFiniteToAmbient f ybar x U u ≫
        (inverseAmbientOpen f ybar x U u).ι ≫ isoBaseChangeMap f ybar x U u := by
    rw [← Category.assoc (inverseFiniteToAmbient f ybar x U u),
      inverseFiniteToAmbient_ι, inverseFiniteToBaseChange_isoBaseChangeMap]
    change d ≫ (g ≫ (sourceAmbientShrunk f ybar x U u).ι) =
      d ≫ landingFiniteToBaseChange f ybar x U u
    rw [show g ≫ (sourceAmbientShrunk f ybar x U u).ι =
      landingFiniteToBaseChange f ybar x U u from IsOpenImmersion.lift_fac _ _ _]
  have ha : a ≫ O.ι ≫ (sourceAmbientShrunk f ybar x U u).ι =
      (inverseAmbientOpen f ybar x U u).ι ≫ isoBaseChangeMap f ybar x U u := by
    dsimp only [a]
    rw [Category.assoc, Scheme.Hom.isoImage_inv_ι]
    exact morphismRestrict_ι _ _
  have hda : d ≫ g = inverseFiniteToAmbient f ybar x U u ≫ a ≫ O.ι := by
    rw [← cancel_mono (sourceAmbientShrunk f ybar x U u).ι]
    simpa only [Category.assoc, ha] using hd
  let d' := (g ⁻¹ᵁ O).instIsOpenImmersionι.lift (g ⁻¹ᵁ O).ι d (by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change g (d w) ∈ O
    change (d ≫ g) w ∈ O
    rw [hda]
    exact (a (inverseFiniteToAmbient f ybar x U u w)).property)
  have hd' : d' ≫ (g ∣_ O) = inverseFiniteToAmbient f ybar x U u ≫ a := by
    rw [← cancel_mono O.ι]
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc,
      IsOpenImmersion.lift_fac]
    simpa only [Category.assoc] using hda
  have hdb : inverseFiniteToAmbient f ybar x U u ≫ b = d := by
    change inverseFiniteToAmbient f ybar x U u ≫ a ≫ e.inv ≫ (g ⁻¹ᵁ O).ι = d
    rw [← Category.assoc (inverseFiniteToAmbient f ybar x U u), ← hd']
    have he : (g ∣_ O) ≫ e.inv = 𝟙 _ := e.hom_inv_id
    simp only [Category.assoc]
    rw [← Category.assoc (g ∣_ O) e.inv, he, Category.id_comp]
    exact IsOpenImmersion.lift_fac _ _ _
  have hdι : d ≫ (landingFiniteOpen f ybar x U u).ι =
      (inverseFiniteOpen f ybar x U u).ι ≫ isoPullbackMap f ybar x U u :=
    morphismRestrict_ι _ _
  have hi : inverse ≫ (inverseFiniteOpen f ybar x U u).ι = c :=
    IsOpenImmersion.lift_fac _ _ _
  have hid : inverse ≫ d = b := by
    rw [← cancel_mono (landingFiniteOpen f ybar x U u).ι]
    simp only [Category.assoc]
    rw [hdι, ← Category.assoc inverse (inverseFiniteOpen f ybar x U u).ι, hi, hc]
  haveI : IsOpenImmersion (isoBaseChangeMap f ybar x U u) := by
    change IsOpenImmersion
      (pullback.map (inverseBaseEtale f ybar x U u).hom f
        (landingBaseEtale f ybar x U u).hom f
        (isoBaseOpen f ybar x U u).ι (𝟙 X) (𝟙 Y)
        (by
          change ((isoBaseOpen f ybar x U u).ι ≫
            (landingBaseEtale f ybar x U u).hom) ≫ 𝟙 Y = _
          exact Category.comp_id _)
        ((Category.comp_id f).trans (Category.id_comp f).symm))
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (inferInstance : IsOpenImmersion (isoBaseOpen f ybar x U u).ι)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 X)) rfl rfl
  exact
    { hom := inverseFiniteToAmbient f ybar x U u
      inv := inverse
      hom_inv_id := by
        rw [← cancel_mono (inverseFiniteOpen f ybar x U u).ι]
        simp only [Category.assoc, Category.id_comp]
        rw [IsOpenImmersion.lift_fac]
        apply pullback.hom_ext
        · dsimp only [c]
          rw [Category.assoc, pullback.lift_fst,
            ← Category.assoc (inverseFiniteToAmbient f ybar x U u), hdb]
          dsimp only [d]
          rw [morphismRestrict_ι_assoc]
          simp only [inverseFiniteOpen, isoPullbackMap, pullback.map, Category.assoc,
            pullback.lift_fst, pullback.lift_fst_assoc,
            Category.comp_id, Category.id_comp] <;> rfl
        · dsimp only [c]
          rw [Category.assoc, pullback.lift_snd,
            ← Category.assoc (inverseFiniteToAmbient f ybar x U u),
            inverseFiniteToAmbient_ι]
          simp only [inverseFiniteToBaseChange, baseChangeToBase, pullback.map,
            Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd,
            Category.comp_id, Category.id_comp, pullbackSymmetry_hom_comp_fst,
            pullbackSymmetry_hom_comp_fst_assoc] <;> rfl
      inv_hom_id := by
        rw [← cancel_mono (inverseAmbientOpen f ybar x U u).ι,
          ← cancel_mono (isoBaseChangeMap f ybar x U u)]
        simpa only [Category.assoc, Category.id_comp, ← hd,
          reassoc_of% hid] using hb }

/-- The canonical morphism from the twice-shrunk finite open to the ambient open is invertible. -/
private theorem inverseFiniteToAmbient_isIso (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsIso (inverseFiniteToAmbient f ybar x U u) :=
  ⟨⟨(inverseFiniteToAmbientIso f ybar x U u).inv,
    (inverseFiniteToAmbientIso f ybar x U u).hom_inv_id,
    (inverseFiniteToAmbientIso f ybar x U u).inv_hom_id⟩⟩

/-- Scheme morphism from the pulled-back `W'` to the original étale neighbourhood
of `x̄`, via the isomorphism with the twice-shrunk finite open. -/
private def inverseAmbientToUScheme (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (inverseAmbientOpen f ybar x U u).toScheme ⟶ U.left :=
  (inverseFiniteToAmbientIso f ybar x U u).inv ≫
    inverseFiniteToU f ybar x U u

/-- The pulled-back `W'` is étale over `X`. -/
private theorem inverseAmbient_isEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Etale
      ((inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToSource f (inverseBaseEtale f ybar x U u)) :=
  inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Restriction morphism of small-étale `X`-schemes from the pulled-back `W'` to
the original neighbourhood of `x̄`. -/
@[no_expose]
def inverseAmbientToU (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Etale.mk
        ((inverseAmbientOpen f ybar x U u).ι ≫
          baseChangeToSource f (inverseBaseEtale f ybar x U u)) ⟶ U :=
  MorphismProperty.Over.homMk (inverseAmbientToUScheme f ybar x U u) (by
    have h : inverseFiniteToAmbient f ybar x U u ≫
        (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToSource f (inverseBaseEtale f ybar x U u) =
      inverseFiniteToU f ybar x U u ≫ U.hom := by
        rw [← Category.assoc, inverseFiniteToAmbient_ι]
        simp [inverseFiniteToBaseChange, inverseFiniteToU, baseChangeToSource,
          Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.map]
    change (inverseFiniteToAmbientIso f ybar x U u).inv ≫
      inverseFiniteToU f ybar x U u ≫ U.hom = _
    rw [← h]
    change (inverseFiniteToAmbientIso f ybar x U u).inv ≫
      (inverseFiniteToAmbientIso f ybar x U u).hom ≫
        (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToSource f (inverseBaseEtale f ybar x U u) = _
    rw [Iso.inv_hom_id_assoc]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back `W'` is finite over the twice-shrunk neighbourhood, by
transporting `inverseFiniteOpen_isFinite` along `W ≅ W'`. -/
private theorem inverseAmbient_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite
      ((inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToBase f (inverseBaseEtale f ybar x U u)) := by
  have h : inverseFiniteToAmbient f ybar x U u ≫
      (inverseAmbientOpen f ybar x U u).ι ≫
      baseChangeToBase f (inverseBaseEtale f ybar x U u) =
    (inverseFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom := by
    rw [← Category.assoc, inverseFiniteToAmbient_ι]
    simp [inverseFiniteToBaseChange, baseChangeToBase, Category.assoc,
      pullbackSymmetry_hom_comp_fst, pullback.map]
  have hform : (inverseAmbientOpen f ybar x U u).ι ≫
      baseChangeToBase f (inverseBaseEtale f ybar x U u) =
    (inverseFiniteToAmbientIso f ybar x U u).inv ≫
      ((inverseFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom) := by
    rw [← h]
    change _ = (inverseFiniteToAmbientIso f ybar x U u).inv ≫
      (inverseFiniteToAmbientIso f ybar x U u).hom ≫
        (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToBase f (inverseBaseEtale f ybar x U u)
    rw [Iso.inv_hom_id_assoc]
  rw [hform]
  exact @AlgebraicGeometry.IsFinite.instCompScheme _ _
    (inverseFiniteToAmbientIso f ybar x U u).inv _
    ((inverseFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom)
    inferInstance (inverseFiniteOpen_isFinite f ybar x U u)

set_option backward.isDefEq.respectTransparency false in
/-- Finite-support pair on the twice-shrunk neighbourhood associated to a section
of `F` on an étale neighbourhood of `x̄`. The subscheme is the pulled-back `W'`,
isomorphic to the selected finite open after the second shrinking. -/
def inverseSupportTerm (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    FiniteSupportTerm f F (inverseBaseEtale f ybar x U u) :=
  @FiniteSupportTerm.of X Y f F (inverseBaseEtale f ybar x U u)
    (inverseAmbientOpen f ybar x U u).toScheme
    (inverseAmbientOpen f ybar x U u).ι inferInstance
    (by exact inverseAmbient_isFinite f ybar x U u)
    (inverseAmbientOpen f ybar x U u)
    (by
      rintro _ ⟨z, rfl⟩
      exact z.property)
    (by
      have h : (inverseAmbientOpen f ybar x U u).ι ⁻¹'
          Set.range (inverseAmbientOpen f ybar x U u).ι = Set.univ := by
        ext z
        simp
      rw [h]
      exact isClosed_univ)
    ((F.1.map (inverseAmbientToU f ybar x U u).op).hom s)
    (by
      unfold sectionsSupportedIn
      rw [mem_abelianSheafSectionsSupportedIn_iff]
      intro z _
      exact ⟨z, rfl⟩)

/-- The inverse representative uses the constructed finite ambient open. -/
theorem inverseSupportTerm_ambient
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    (inverseSupportTerm f ybar F x U u s).ambient =
      inverseAmbientOpen f ybar x U u := rfl

/-- The section of the inverse representative is restriction along its
constructed map to the original neighbourhood. -/
theorem inverseSupportTerm_sec
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    (inverseSupportTerm f ybar F x U u s).sec =
      (F.1.map (inverseAmbientToU f ybar x U u).op).hom s := rfl

/-- Coefficients and sections do not affect the admissible support of the
inverse representative. In particular tensoring may use this same chart. -/
theorem inverseSupportTerm_admissible
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (t : G.1.obj (op U)) :
    Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s) =
      Admissible.ofTerm f (inverseSupportTerm f ybar G x U u t) := rfl

/-- The inverse support term is finite over the twice-shrunk base and isomorphic to the pulled-back finite open. -/
private theorem inverseSupportTerm_spec (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    (inverseSupportTerm f ybar F x U u s).subscheme =
        (inverseAmbientOpen f ybar x U u).toScheme ∧
      IsFinite
        ((inverseSupportTerm f ybar F x U u s).ι ≫
          baseChangeToBase f (inverseBaseEtale f ybar x U u)) ∧
      IsIso (inverseFiniteToAmbient f ybar x U u) :=
  ⟨rfl, (inverseSupportTerm f ybar F x U u s).toBase_isFinite,
    inverseFiniteToAmbient_isIso f ybar x U u⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse support chart contains a lift of the marked geometric
point which recovers the original lift to `U`. -/
private theorem inverseSupportTerm_markedLift
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∃ l : Spec (.of ybar.K) ⟶ (inverseAmbientOpen f ybar x U u).toScheme,
      l ≫ inverseAmbientToUScheme f ybar x U u = u.left ∧
      l ≫ (inverseAmbientOpen f ybar x U u).ι =
        pairingSchemeHom f ybar (inverseBaseLift f ybar x U u) x := by
  have hu : u.left ≫ U.hom = x.lift := CategoryTheory.Over.w u
  let q : Spec (.of ybar.K) ⟶
      pullback (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom :=
    pullback.lift u.left (inverseBaseLiftScheme f ybar x U u) (by
    rw [inverseBaseLiftScheme_fac, ← Category.assoc, hu]
    exact x.fac)
  have hq : q ≫ isoPullbackMap f ybar x U u = landingPullbackLift f ybar x U u := by
    apply pullback.hom_ext
    · simp only [q, isoPullbackMap, landingPullbackLift, pullback.map,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
    · simp only [q, isoPullbackMap, landingPullbackLift, pullback.map,
        Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact IsOpenImmersion.lift_fac _ _ _
  let d := (inverseFiniteOpen f ybar x U u).instIsOpenImmersionι.lift
    (inverseFiniteOpen f ybar x U u).ι q (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change (q ≫ isoPullbackMap f ybar x U u) z ∈ landingFiniteOpen f ybar x U u
      rw [hq, Subsingleton.elim z (default : Spec (.of ybar.K))]
      exact landingPullbackLift_mem f ybar x U u)
  have hd : d ≫ (inverseFiniteOpen f ybar x U u).ι = q :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨d ≫ inverseFiniteToAmbient f ybar x U u, ?_, ?_⟩
  · change (d ≫ (inverseFiniteToAmbientIso f ybar x U u).hom) ≫
      (inverseFiniteToAmbientIso f ybar x U u).inv ≫ inverseFiniteToU f ybar x U u = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    rw [inverseFiniteToU, ← Category.assoc, hd]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, inverseFiniteToAmbient_ι]
    rw [inverseFiniteToBaseChange, ← Category.assoc d (inverseFiniteOpen f ybar x U u).ι, hd]
    apply pullback.hom_ext <;>
      simp [q, pairingSchemeHom, inverseBaseLift, pullback.map, Category.assoc, hu,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The actual pairing point belongs to the inverse support ambient. -/
private theorem inverseSupportTerm_pairing_mem
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    pairingPoint f ybar (inverseBaseLift f ybar x U u) x ∈
      inverseAmbientOpen f ybar x U u := by
  obtain ⟨l, _, hl⟩ := inverseSupportTerm_markedLift f ybar x U u
  change pairingSchemeHom f ybar (inverseBaseLift f ybar x U u) x default ∈ _
  rw [← hl, Scheme.Hom.comp_apply]
  exact (l default).property

set_option backward.isDefEq.respectTransparency false in
/-- The section in the inverse representative has the original germ at its
marked lift. This calculation concerns that representative, independently of
neighbourhood-transition compatibility. -/
private theorem inverseSupportTerm_supportGerm
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    supportGerm f ybar F (inverseBaseLift f ybar x U u)
        (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)) x
        (inverseSupportTerm_pairing_mem f ybar x U u)
        ⟨(inverseSupportTerm f ybar F x U u s).sec,
          (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩ =
      (toSmallEtalePoint x.point).toPresheafFiber U u F.1 s := by
  let A := Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)
  let hx := inverseSupportTerm_pairing_mem f ybar x U u
  obtain ⟨l, hlU, hlι⟩ := inverseSupportTerm_markedLift f ybar x U u
  have hl : ambientOpenLift f ybar (inverseBaseLift f ybar x U u) A x hx = l := by
    apply (cancel_mono (inverseAmbientOpen f ybar x U u).ι).mp
    exact (IsOpenImmersion.lift_fac _ _ _).trans hlι.symm
  have hv : (toSmallEtalePoint x.point).fiber.map (inverseAmbientToU f ybar x U u)
      (ambientFiberLift f ybar (inverseBaseLift f ybar x U u) A x hx) = u := by
    apply CategoryTheory.Over.OverMorphism.ext
    change ambientOpenLift f ybar (inverseBaseLift f ybar x U u) A x hx ≫
      inverseAmbientToUScheme f ybar x U u = u.left
    rw [hl]
    exact hlU
  have hw := (toSmallEtalePoint x.point).toPresheafFiber_w_apply
    (inverseAmbientToU f ybar x U u)
    (ambientFiberLift f ybar (inverseBaseLift f ybar x U u) A x hx) F.1 s
  rw [hv] at hw
  exact hw

/-- The explicit finite-support germ attached to a section on a pointed étale
neighbourhood. The zero and addition laws hold on the same support chart. -/
private def stalkToLowerShriekPresheafFiber_sectionHom
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U) :
    F.1.obj (op U) ⟶
      (toSmallEtalePoint ybar).presheafFiber.obj ((lowerShriekPresheaf f).obj F) :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦
        (toSmallEtalePoint ybar).toPresheafFiber
          (inverseBaseEtale f ybar x U u)
          (inverseBaseLift f ybar x U u)
          ((lowerShriekPresheaf f).obj F)
          (ofTerm f F (inverseBaseEtale f ybar x U u)
            (inverseSupportTerm f ybar F x U u s))
      map_zero' := by
        let A := Admissible.ofTerm f (inverseSupportTerm f ybar F x U u 0)
        let σ : sections f F A :=
          ⟨(inverseSupportTerm f ybar F x U u 0).sec,
            (inverseSupportTerm f ybar F x U u 0).mem_sectionsSupportedIn⟩
        change (toSmallEtalePoint ybar).toPresheafFiber
          (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
          ((lowerShriekPresheaf f).obj F)
          ((colimit.ι (diagram f F _) A) σ) = 0
        have hz : σ = 0 :=
          Subtype.ext (map_zero (F.1.map (inverseAmbientToU f ybar x U u).op).hom)
        rw [hz]
        exact map_zero (((toSmallEtalePoint ybar).toPresheafFiber
            (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
            ((lowerShriekPresheaf f).obj F)).hom.comp
              (colimit.ι (diagram f F _) A).hom)
      map_add' := by
        intro s t
        let A := Admissible.ofTerm f (inverseSupportTerm f ybar F x U u 0)
        let σ : F.1.obj (op U) → sections f F A := fun s ↦
          ⟨(inverseSupportTerm f ybar F x U u s).sec,
            (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩
        change (toSmallEtalePoint ybar).toPresheafFiber
          (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
          ((lowerShriekPresheaf f).obj F)
          ((colimit.ι (diagram f F _) A) (σ (s + t))) =
            (toSmallEtalePoint ybar).toPresheafFiber
          (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
          ((lowerShriekPresheaf f).obj F)
              ((colimit.ι (diagram f F _) A) (σ s)) +
            (toSmallEtalePoint ybar).toPresheafFiber
          (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
          ((lowerShriekPresheaf f).obj F)
              ((colimit.ι (diagram f F _) A) (σ t))
        have ha : σ (s + t) = σ s + σ t :=
          Subtype.ext (map_add (F.1.map (inverseAmbientToU f ybar x U u).op).hom s t)
        rw [ha]
        exact map_add (((toSmallEtalePoint ybar).toPresheafFiber
            (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
            ((lowerShriekPresheaf f).obj F)).hom.comp
              (colimit.ι (diagram f F _) A).hom) (σ s) (σ t) }

/-- The two base neighbourhoods used for a neighbourhood transition have a
common pointed étale refinement. This uses the native cofilteredness theorem
for the geometric point, rather than the unproved ReasLib neighbourhood API. -/
private theorem inverseBaseEtale_commonRefinement
    (x : Fiber f ybar) {U V : X.Etale} (g : U ⟶ V)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∃ (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W)
      (a : W ⟶ inverseBaseEtale f ybar x U u)
      (b : W ⟶ inverseBaseEtale f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)),
      (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u ∧
      (toSmallEtalePoint ybar).fiber.map b w =
        inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u) := by
  obtain ⟨W, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk (toSmallEtalePoint ybar).fiber
      (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u))
    (Functor.elementsMk (toSmallEtalePoint ybar).fiber
      (inverseBaseEtale f ybar x V ((toSmallEtalePoint x.point).fiber.map g u))
      (inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)))
  exact ⟨W.1, W.2, a.1, b.1, a.2, b.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the explicit inverse representative is the coprojection of
its pulled-back supported section. -/
private theorem inverseSupportTerm_restriction
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) {W : Y.Etale}
    (a : W ⟶ inverseBaseEtale f ybar x U u) :
    let t := inverseSupportTerm f ybar F x U u s
    let A := Admissible.ofTerm f t
    ((lowerShriekPresheaf f).obj F).map a.op (ofTerm f F _ t) =
      (colimit.ι (diagram f F W) (Admissible.pullback f a A))
        ((restriction f F a).app A ⟨t.sec, t.mem_sectionsSupportedIn⟩) := by
  dsimp only
  let A := Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)
  have h : colimit.ι (diagram f F _) A ≫ ((lowerShriekPresheaf f).obj F).map a.op =
      (restriction f F a).app A ≫
        colimit.ι (diagram f F W) (Admissible.pullback f a A) := by
    simp only [lowerShriekPresheaf, ι_colimMap_assoc, colimit.ι_pre]
    rfl
  exact ConcreteCategory.congr_hom h _

omit fQuasiFinite fLocallyFiniteType in
/-- Two finite open charts with the same fibre agree after shrinking the base.
No separation hypothesis on the ambient scheme is needed: each bad locus is
closed inside its own finite chart, so its image in the base is closed. -/
private theorem finiteOpens_agree_near_fiber
    {Z S : Scheme.{u}} (p : Z ⟶ S) (A B : Z.Opens)
    [IsFinite (A.ι ≫ p)] [IsFinite (B.ι ≫ p)]
    (s : S) (h_fiber : ∀ z : Z, p z = s → (z ∈ A ↔ z ∈ B)) :
    ∃ T : S.Opens, s ∈ T ∧ ∀ z : Z, p z ∈ T → (z ∈ A ↔ z ∈ B) := by
  let badA : Set S := (A.ι ≫ p) '' (A.ι ⁻¹' (B : Set Z)ᶜ)
  let badB : Set S := (B.ι ≫ p) '' (B.ι ⁻¹' (A : Set Z)ᶜ)
  have hA : IsClosed badA :=
    (A.ι ≫ p).isClosedMap _ (B.isOpen.isClosed_compl.preimage A.ι.continuous)
  have hB : IsClosed badB :=
    (B.ι ≫ p).isClosedMap _ (A.isOpen.isClosed_compl.preimage B.ι.continuous)
  refine ⟨⟨(badA ∪ badB)ᶜ, (hA.union hB).isOpen_compl⟩, ?_, ?_⟩
  · change s ∉ badA ∪ badB
    rintro (⟨z, hz, hp⟩ | ⟨z, hz, hp⟩)
    · exact hz ((h_fiber z.val hp).mp z.property)
    · exact hz ((h_fiber z.val hp).mpr z.property)
  · intro z hz
    constructor
    · intro hzA
      by_contra hzB
      exact hz (Or.inl ⟨⟨z, hzA⟩, hzB, rfl⟩)
    · intro hzB
      by_contra hzA
      exact hz (Or.inr ⟨⟨z, hzB⟩, hzA, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- After a pointed base change, the marked germ of the inverse representative
is still the germ of the original section. This does not assert equality of
finite-support classes away from the marked point. -/
private theorem inverseSupportTerm_restriction_supportGerm
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) {W : Y.Etale}
    (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u)
    (hx : pairingPoint f ybar w x ∈
      (Admissible.pullback f a
        (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))).ambient) :
    supportGerm f ybar F w
        (Admissible.pullback f a
          (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))) x hx
        ((restriction f F a).app _
          ⟨(inverseSupportTerm f ybar F x U u s).sec,
            (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩) =
      (toSmallEtalePoint x.point).toPresheafFiber U u F.1 s := by
  have hx' : pairingPoint f ybar ((toSmallEtalePoint ybar).fiber.map a w) x ∈
      (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)).ambient := by
    rw [ha]
    exact inverseSupportTerm_pairing_mem f ybar x U u
  rw [supportGerm_baseChange f ybar F a w _ x hx hx']
  simpa only [ha] using inverseSupportTerm_supportGerm f ybar F x U u s

omit fQuasiFinite fLocallyFiniteType in
/-- Two open subschemes finite over the base and with the same distinguished
fibre agree over an open neighbourhood of that base point. The two closed
images removed from the base are the images of the complements of `A ⊓ B`
inside `A` and `B`; no finiteness assertion about their union is needed. -/
theorem FiniteSupport.finiteOpens_eq_near_of_fiber_eq
    {T S : Scheme.{u}} (p : T ⟶ S) (A B : T.Opens)
    [IsFinite (A.ι ≫ p)] [IsFinite (B.ι ≫ p)] (s : S)
    (h : ∀ t : T, p t = s → (t ∈ A ↔ t ∈ B)) :
    ∃ O : S.Opens, s ∈ O ∧
      ∀ t : T, p t ∈ O → (t ∈ A ↔ t ∈ B) := by
  let C := A ⊓ B
  let pA := A.ι ≫ p
  let pB := B.ι ≫ p
  let E₁ := pA '' (A.ι ⁻¹' (C : Set T)ᶜ)
  let E₂ := pB '' (B.ι ⁻¹' (C : Set T)ᶜ)
  have hE₁ : IsClosed E₁ :=
    pA.isClosedMap _ (C.isOpen.isClosed_compl.preimage A.ι.continuous)
  have hE₂ : IsClosed E₂ :=
    pB.isClosedMap _ (C.isOpen.isClosed_compl.preimage B.ι.continuous)
  let O : S.Opens := ⟨(E₁ ∪ E₂)ᶜ, (hE₁.union hE₂).isOpen_compl⟩
  refine ⟨O, ?_, ?_⟩
  · change s ∉ E₁ ∪ E₂
    rintro (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)
    · exact ht ⟨t.property, (h t.val hp).mp t.property⟩
    · exact ht ⟨(h t.val hp).mpr t.property, t.property⟩
  · intro t ht
    show t ∈ A ↔ t ∈ B
    constructor
    · intro hA
      by_contra hB
      exact ht (Or.inl ⟨⟨t, hA⟩, fun hC ↦ hB hC.2, rfl⟩)
    · intro hB
      by_contra hA
      exact ht (Or.inr ⟨⟨t, hB⟩, fun hC ↦ hA hC.1, rfl⟩)

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- The closed-image shrinking can be made in the category of pointed étale
neighbourhoods. The equality is of actual pulled-back opens, and the canonical
maps from their common intersection commute with the original restrictions. -/
theorem FiniteSupport.finiteOpens_commonPointedRestriction
    {W : Y.Etale} (w : (toSmallEtalePoint ybar).fiber.obj W)
    (A B : (baseChangeScheme f W).Opens)
    [IsFinite (A.ι ≫ baseChangeToBase f W)]
    [IsFinite (B.ι ≫ baseChangeToBase f W)]
    (h : ∀ t : baseChangeScheme f W,
      baseChangeToBase f W t = w.left (default : Spec (.of ybar.K)) →
        (t ∈ A ↔ t ∈ B)) :
    ∃ (W' : Y.Etale) (w' : (toSmallEtalePoint ybar).fiber.obj W') (c : W' ⟶ W),
      (toSmallEtalePoint ybar).fiber.map c w' = w ∧
      baseChangeSchemeMap f c ⁻¹ᵁ A = baseChangeSchemeMap f c ⁻¹ᵁ B ∧
      (baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_left : A ⊓ B ≤ A)) ≫
          preimageSchemeHom f c A ≫ A.ι =
        (baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_right : A ⊓ B ≤ B)) ≫
          preimageSchemeHom f c B ≫ B.ι := by
  obtain ⟨O, hw, hO⟩ := finiteOpens_eq_near_of_fiber_eq
    (baseChangeToBase f W) A B (w.left (default : Spec (.of ybar.K))) h
  let W' : Y.Etale := Etale.mk (O.ι ≫ W.hom)
  let c : W' ⟶ W := MorphismProperty.Over.homMk O.ι rfl
  let l : Spec (.of ybar.K) ⟶ O.toScheme :=
    O.instIsOpenImmersionι.lift O.ι w.left (by
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨w.left z, ?_⟩, rfl⟩
      rw [Subsingleton.elim z (default : Spec (.of ybar.K))]
      exact hw)
  have hl : l ≫ O.ι = w.left := IsOpenImmersion.lift_fac _ _ _
  let w' : (toSmallEtalePoint ybar).fiber.obj W' :=
    CategoryTheory.Over.homMk l (by
      change l ≫ (O.ι ≫ W.hom) = ybar.hom
      rw [← Category.assoc, hl]
      exact CategoryTheory.Over.w w)
  refine ⟨W', w', c, ?_, ?_, ?_⟩
  · apply CategoryTheory.Over.OverMorphism.ext
    exact hl
  · ext t
    apply hO
    have hp : baseChangeSchemeMap f c ≫ baseChangeToBase f W =
        baseChangeToBase f W' ≫ O.ι := pullback.lift_fst _ _ _
    change (baseChangeSchemeMap f c ≫ baseChangeToBase f W) t ∈ O
    rw [hp]
    exact (baseChangeToBase f W' t).property
  · simp only [preimageSchemeHom, Category.assoc, IsOpenImmersion.lift_fac,
      Scheme.homOfLE_ι_assoc]

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- When two pulled-back opens agree, the canonical maps from their pulled-back
intersection are isomorphisms. Together with the restriction square, these
give the specified identification of the two finite opens. -/
theorem FiniteSupport.equalPreimage_intersection_inclusions_isIso
    {T S : Scheme.{u}} (k : T ⟶ S) (A B : S.Opens)
    (h : k ⁻¹ᵁ A = k ⁻¹ᵁ B) :
    IsIso (T.homOfLE (k.preimage_mono (inf_le_left : A ⊓ B ≤ A))) ∧
      IsIso (T.homOfLE (k.preimage_mono (inf_le_right : A ⊓ B ≤ B))) := by
  have hi {U V : T.Opens} (i : U ≤ V) (e : U = V) : IsIso (T.homOfLE i) := by
    subst V
    rw [Scheme.homOfLE_rfl]
    infer_instance
  have hA : k ⁻¹ᵁ (A ⊓ B) = k ⁻¹ᵁ A := by
    ext t
    change (k t ∈ A ∧ k t ∈ B) ↔ k t ∈ A
    have ht : k t ∈ A ↔ k t ∈ B :=
      Iff.of_eq (congrArg (fun O : T.Opens ↦ t ∈ O) h)
    exact ⟨And.left, fun hA ↦ ⟨hA, ht.mp hA⟩⟩
  exact ⟨hi _ hA, hi _ (hA.trans h)⟩

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- A singleton fibre with purely inseparable residue extension has at most
one lift of any fixed field-valued point. This is a fibrewise form of the
field-valued-point criterion for universal injectivity. -/
theorem FiniteSupport.fieldLift_unique_of_singleton_purelyInseparable
    {T S : Scheme.{u}} (p : T ⟶ S) {K : Type u} [Field K]
    (v : Spec (.of K) ⟶ S) (z : T)
    (hz : ∀ t : T, p t = v (IsLocalRing.closedPoint K) → t = z)
    (hpure : (p.residueFieldMap z).hom.IsPurelyInseparable)
    (l m : Spec (.of K) ⟶ T) (hl : l ≫ p = v) (hm : m ≫ p = v) : l = m := by
  have hel : l (IsLocalRing.closedPoint K) = z := hz _
    (congrArg (fun k : Spec (.of K) ⟶ S ↦ k (IsLocalRing.closedPoint K)) hl)
  have hem : m (IsLocalRing.closedPoint K) = z := hz _
    (congrArg (fun k : Spec (.of K) ⟶ S ↦ k (IsLocalRing.closedPoint K)) hm)
  have he := hel.trans hem.symm
  obtain ⟨e, h⟩ := Scheme.SpecToEquivOfField_eq_iff.mp
    (congrArg (S.SpecToEquivOfField K) (hl.trans hm.symm))
  have hcomp : p.residueFieldMap (l (IsLocalRing.closedPoint K)) ≫
      T.descResidueField (Scheme.stalkClosedPointTo l) =
      (S.residueFieldCongr (congrArg p he)).hom ≫
        p.residueFieldMap (m (IsLocalRing.closedPoint K)) ≫
          T.descResidueField (Scheme.stalkClosedPointTo m) := by
    simpa only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk,
      Scheme.descResidueField_stalkClosedPointTo_comp] using h
  rw [← p.residueFieldMap_congr'_assoc he, CommRingCat.hom_ext_iff] at hcomp
  apply (T.SpecToEquivOfField K).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  dsimp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk]
  have hpl : (p.residueFieldMap (l (IsLocalRing.closedPoint K))).hom.IsPurelyInseparable :=
    hel.symm ▸ hpure
  algebraize [(p.residueFieldMap (l (IsLocalRing.closedPoint K))).hom]
  refine ⟨he, CommRingCat.hom_ext ?_⟩
  exact IsPurelyInseparable.injective_comp_algebraMap
    (S.residueField (p (l (IsLocalRing.closedPoint K))))
    (T.residueField (l (IsLocalRing.closedPoint K))) _ hcomp

set_option backward.isDefEq.respectTransparency false in
/-- The selected ordinary singleton fibre and its purely inseparable residue
extension give a singleton fibre of geometric lifts as well. -/
private theorem finiteNeighborhoodOpen_uniqueLift
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (l m : Spec (.of ybar.K) ⟶ (finiteNeighborhoodOpen f ybar x U u).toScheme)
    (hl : l ≫ (finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom =
        finiteNeighborhoodBaseLiftScheme f ybar x U u)
    (hm : m ≫ (finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom =
        finiteNeighborhoodBaseLiftScheme f ybar x U u) : l = m := by
  have he : finiteNeighborhoodPoint f ybar x U u =
      finiteNeighborhoodSelected f ybar x U u (0 : Fin 1)
        (finiteNeighborhoodIndex f ybar x U u) := by
    apply Subtype.ext
    exact finiteNeighborhoodIndex_spec f ybar x U u
  apply FiniteSupport.fieldLift_unique_of_singleton_purelyInseparable
    ((finiteNeighborhoodOpen f ybar x U u).ι ≫ pullback.snd _ _)
    (finiteNeighborhoodBaseLiftScheme f ybar x U u)
    (finiteNeighborhoodPoint f ybar x U u) ?_ ?_ l m hl hm
  · intro t ht
    apply (finiteNeighborhoodOpen_spec f ybar x U u).2.1 t
    rw [ht, Subsingleton.elim (IsLocalRing.closedPoint ybar.K)
      (default : Spec (.of ybar.K))]
    exact finiteNeighborhoodBaseLiftScheme_apply f ybar x U u
  · rw [he]
    exact finiteNeighborhoodFamily_residue_pure f ybar x U u (0 : Fin 1)
      (finiteNeighborhoodIndex f ybar x U u)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism with the finite chart transports uniqueness of geometric
lifts to the actual inverse ambient open. -/
private theorem inverseAmbientOpen_uniqueLift
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (l m : Spec (.of ybar.K) ⟶ (inverseAmbientOpen f ybar x U u).toScheme)
    (hl : l ≫ (inverseAmbientOpen f ybar x U u).ι ≫
      baseChangeToBase f (inverseBaseEtale f ybar x U u) =
        inverseBaseLiftScheme f ybar x U u)
    (hm : m ≫ (inverseAmbientOpen f ybar x U u).ι ≫
      baseChangeToBase f (inverseBaseEtale f ybar x U u) =
        inverseBaseLiftScheme f ybar x U u) : l = m := by
  let e := inverseFiniteToAmbientIso f ybar x U u
  let q := e.inv ≫
    (isoPullbackMap f ybar x U u ∣_ landingFiniteOpen f ybar x U u) ≫
      (shrunkPullbackMap f ybar x U u ∣_ finiteNeighborhoodOpen f ybar x U u)
  have hfinbase : inverseFiniteToAmbient f ybar x U u ≫
      (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToBase f (inverseBaseEtale f ybar x U u) =
      (inverseFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom := by
    rw [← Category.assoc, inverseFiniteToAmbient_ι]
    simp [inverseFiniteToBaseChange, baseChangeToBase, Category.assoc,
      pullbackSymmetry_hom_comp_fst, pullback.map]
  have hq : q ≫ (finiteNeighborhoodOpen f ybar x U u).ι =
      e.inv ≫ (inverseFiniteOpen f ybar x U u).ι ≫
        isoPullbackMap f ybar x U u ≫ shrunkPullbackMap f ybar x U u := by
    dsimp only [q]
    simp only [landingFiniteOpen, inverseFiniteOpen, Category.assoc, morphismRestrict_ι_assoc,
      morphismRestrict_ι]
  have hs : shrunkPullbackMap f ybar x U u ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom =
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom ≫
        (shrunkBaseOpen f ybar x U u).ι := pullback.lift_snd _ _ _
  have hi : isoPullbackMap f ybar x U u ≫
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom =
      pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom ≫
        (isoBaseOpen f ybar x U u).ι := pullback.lift_snd _ _ _
  have hbase : q ≫ (finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom =
      (inverseAmbientOpen f ybar x U u).ι ≫
        baseChangeToBase f (inverseBaseEtale f ybar x U u) ≫
          (isoBaseOpen f ybar x U u).ι ≫ (shrunkBaseOpen f ybar x U u).ι := by
    rw [← Category.assoc q, hq]
    simp only [Category.assoc, hs, reassoc_of% hi]
    have H := congrArg (fun k ↦ e.inv ≫ k ≫
      (isoBaseOpen f ybar x U u).ι ≫ (shrunkBaseOpen f ybar x U u).ι) hfinbase.symm
    calc
      _ = e.inv ≫ inverseFiniteToAmbient f ybar x U u ≫
          (inverseAmbientOpen f ybar x U u).ι ≫
            baseChangeToBase f (inverseBaseEtale f ybar x U u) ≫
              (isoBaseOpen f ybar x U u).ι ≫ (shrunkBaseOpen f ybar x U u).ι := by
        simpa only [Category.assoc] using H
      _ = _ := by
        change e.inv ≫ e.hom ≫ _ = _
        rw [Iso.inv_hom_id_assoc]
  have hlift : inverseBaseLiftScheme f ybar x U u ≫
      (isoBaseOpen f ybar x U u).ι ≫ (shrunkBaseOpen f ybar x U u).ι =
      finiteNeighborhoodBaseLiftScheme f ybar x U u := by
    simp only [inverseBaseLiftScheme, landingBaseLiftScheme,
      IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]
  have H := finiteNeighborhoodOpen_uniqueLift f ybar x U u (l ≫ q) (m ≫ q)
    (by simpa only [Category.assoc, hbase, reassoc_of% hl, hlift])
    (by simpa only [Category.assoc, hbase, reassoc_of% hm, hlift])
  haveI : IsOpenImmersion (isoPullbackMap f ybar x U u) := by
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 U.left))
      (inferInstance : IsOpenImmersion (isoBaseOpen f ybar x U u).ι) rfl rfl
  haveI : IsOpenImmersion (shrunkPullbackMap f ybar x U u) := by
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 U.left))
      (inferInstance : IsOpenImmersion (shrunkBaseOpen f ybar x U u).ι) rfl rfl
  apply (cancel_mono e.inv).mp
  apply (cancel_mono (inverseFiniteOpen f ybar x U u).ι).mp
  apply (cancel_mono (isoPullbackMap f ybar x U u)).mp
  apply (cancel_mono (shrunkPullbackMap f ybar x U u)).mp
  simpa only [Category.assoc, hq] using
    congrArg (fun k ↦ k ≫ (finiteNeighborhoodOpen f ybar x U u).ι) H

set_option backward.isDefEq.respectTransparency false in
/-- The geometric fibre of an inverse ambient open consists of the marked
geometric point. Uniqueness uses the purely inseparable residue extension of
the selected finite chart, rather than ordinary singleton fibres alone. -/
private theorem inverseAmbientOpen_pairing_mem_iff
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) (z : Fiber f ybar) :
    pairingPoint f ybar (inverseBaseLift f ybar x U u) z ∈
      inverseAmbientOpen f ybar x U u ↔ z = x := by
  constructor
  · intro hz
    let A := inverseAmbientOpen f ybar x U u
    let l : Spec (.of ybar.K) ⟶ A.toScheme :=
      A.instIsOpenImmersionι.lift A.ι
        (pairingSchemeHom f ybar (inverseBaseLift f ybar x U u) z) (by
          rintro _ ⟨t, rfl⟩
          refine ⟨⟨pairingSchemeHom f ybar (inverseBaseLift f ybar x U u) z t, ?_⟩, rfl⟩
          rw [Subsingleton.elim t (default : Spec (.of ybar.K))]
          exact hz)
    have hl : l ≫ A.ι = pairingSchemeHom f ybar (inverseBaseLift f ybar x U u) z :=
      IsOpenImmersion.lift_fac _ _ _
    obtain ⟨m, _, hm⟩ := inverseSupportTerm_markedLift f ybar x U u
    have H : l = m := inverseAmbientOpen_uniqueLift f ybar x U u l m
      (by rw [← Category.assoc, hl]; exact pullback.lift_fst _ _ _)
      (by rw [← Category.assoc, hm]; exact pullback.lift_fst _ _ _)
    have hh := hl.symm.trans ((congrArg (fun k ↦ k ≫ A.ι) H).trans hm)
    have hs := congrArg
      (fun k ↦ k ≫ baseChangeToSource f (inverseBaseEtale f ybar x U u)) hh
    have hLift : z.lift = x.lift := by
      simpa only [pairingSchemeHom, baseChangeToSource_eq_snd, pullback.lift_snd] using hs
    cases z
    cases x
    cases hLift
    rfl
  · intro h
    subst z
    exact inverseSupportTerm_pairing_mem f ybar x U u

set_option backward.isDefEq.respectTransparency false in
/-- A pointed change of base preserves the singleton geometric fibre of the
actual inverse ambient open. -/
private theorem inverseAmbientOpen_pullback_pairing_mem_iff
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) {W : Y.Etale}
    (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u)
    (z : Fiber f ybar) :
    pairingPoint f ybar w z ∈
      baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u ↔ z = x := by
  change baseChangeSchemeMap f a (pairingPoint f ybar w z) ∈
    (inverseAmbientOpen f ybar x U u : Set _) ↔ z = x
  rw [pairingPoint_baseChange, ha]
  exact inverseAmbientOpen_pairing_mem_iff f ybar x U u z

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Finiteness of an ambient open over the base is preserved by the actual
small-étale base-change map. -/
theorem FiniteSupport.finiteOpen_baseChange_isFinite
    {V W : Y.Etale} (a : W ⟶ V) (A : (baseChangeScheme f V).Opens)
    (hA : IsFinite (A.ι ≫ baseChangeToBase f V)) :
    IsFinite ((baseChangeSchemeMap f a ⁻¹ᵁ A).ι ≫ baseChangeToBase f W) := by
  have hfst : baseChangeSchemeMap f a ≫ baseChangeToBase f V =
      baseChangeToBase f W ≫ a.left := pullback.lift_fst _ _ _
  have hsnd : baseChangeSchemeMap f a ≫ pullback.snd V.hom f =
      pullback.snd W.hom f := pullback.lift_snd _ _ _
  have ha : a.left ≫ V.hom = W.hom := a.w
  have sq : IsPullback (baseChangeSchemeMap f a) (baseChangeToBase f W)
      (baseChangeToBase f V) a.left := by
    apply IsPullback.flip
    apply IsPullback.of_bot _ hfst.symm (IsPullback.of_hasPullback V.hom f)
    rw [hsnd, ha]
    exact IsPullback.of_hasPullback W.hom f
  exact MorphismProperty.of_isPullback
    (((isPullback_morphismRestrict (baseChangeSchemeMap f a) A).flip.paste_horiz
      sq.flip).flip) hA

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- A point of a finite distinguished fibre admits a lift with the fixed
algebraically closed field of the base geometric point. The residue-field
embedding is used only inside this existence proof. -/
theorem FiniteSupport.finitePoint_fieldLift_exists
    {T S : Scheme.{u}} (p : T ⟶ S) [IsFinite p]
    {K : Type u} [Field K] [IsAlgClosed K] (v : Spec (.of K) ⟶ S)
    (t : T) (ht : p t = v (default : Spec (.of K))) :
    ∃ l : Spec (.of K) ⟶ T, l ≫ p = v ∧ l (default : Spec (.of K)) = t := by
  let e := ht.trans (specToEquivOfField_fst_eq_apply v).symm
  letI := Scheme.Hom.residueFieldAlgebra p t
  letI : Algebra (S.residueField (p t)) K :=
    ((S.residueFieldCongr e).hom ≫ (SpecToEquivOfField K S v).2).hom.toAlgebra
  letI : Module.Finite (S.residueField (p t)) (T.residueField t) :=
    Scheme.Hom.QuasiFiniteAt.moduleFinite_residueField (Scheme.Hom.quasiFiniteAt p t)
  let φ : T.residueField t →ₐ[S.residueField (p t)] K := IsAlgClosed.lift
  let ψ : T.residueField t ⟶ CommRingCat.of K := CommRingCat.ofHom φ.toRingHom
  have hψ : p.residueFieldMap t ≫ ψ =
      (S.residueFieldCongr e).hom ≫ (SpecToEquivOfField K S v).2 := by
    ext a
    exact φ.commutes a
  refine ⟨Spec.map ψ ≫ T.fromSpecResidueField t, ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc, hψ]
    simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
    exact (SpecToEquivOfField K S).left_inv v
  · simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- For a finite ambient open, a singleton geometric fibre gives the
corresponding singleton ordinary fibre. -/
private theorem finiteAmbient_uniqueFiber_of_pairing_mem_iff {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : (baseChangeScheme f V).Opens)
    [IsFinite (A.ι ≫ baseChangeToBase f V)] (x : Fiber f ybar)
    (hx : ∀ t : Fiber f ybar, pairingPoint f ybar v t ∈ A ↔ t = x)
    (z : baseChangeScheme f V) (hzA : z ∈ A)
    (hz : baseChangeToBase f V z = v.left (default : Spec (.of ybar.K))) :
    z = pairingPoint f ybar v x := by
  letI : IsAlgClosed ybar.K := ybar.isAlgClosed
  obtain ⟨l, hl, hlt⟩ := finitePoint_fieldLift_exists
    (A.ι ≫ baseChangeToBase f V) v.left ⟨z, hzA⟩ hz
  let t : Fiber f ybar := Fiber.of (l ≫ A.ι ≫ pullback.snd V.hom f) (by
    have H := congrArg (fun k ↦ k ≫ V.hom) hl
    have hv : v.left ≫ V.hom = ybar.hom := CategoryTheory.Over.w v
    simpa only [Category.assoc, baseChangeToBase,
      pullback.condition] using H.trans hv)
  have hp : pairingSchemeHom f ybar v t = l ≫ A.ι := by
    apply pullback.hom_ext
    · simpa only [pairingSchemeHom, pullback.lift_fst, baseChangeToBase,
        Category.assoc] using hl.symm
    · simp only [pairingSchemeHom, pullback.lift_snd, t, Fiber.of,
        Category.assoc]
  have ht : pairingPoint f ybar v t = z := by
    change pairingSchemeHom f ybar v t (default : Spec (.of ybar.K)) = z
    rw [hp, Scheme.Hom.comp_apply, hlt]
    rfl
  have htA : pairingPoint f ybar v t ∈ A := by rw [ht]; exact hzA
  have htx := (hx t).mp htA
  exact ht.symm.trans (congrArg (pairingPoint f ybar v) htx)

set_option backward.isDefEq.respectTransparency false in
/-- The two actual inverse ambient opens synchronize after a further pointed
open shrinking of the common base. The final equation identifies the original
restriction maps on the common intersection. -/
private theorem inverseSupportTerm_commonAmbientGeometry
    (x : Fiber f ybar) {U V : X.Etale} (g : U ⟶ V)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (b : W ⟶ inverseBaseEtale f ybar x V ((toSmallEtalePoint x.point).fiber.map g u))
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u)
    (hb : (toSmallEtalePoint ybar).fiber.map b w =
      inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)) :
    let A := baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u
    let B := baseChangeSchemeMap f b ⁻¹ᵁ
      inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)
    ∃ (W' : Y.Etale) (w' : (toSmallEtalePoint ybar).fiber.obj W') (c : W' ⟶ W),
      (toSmallEtalePoint ybar).fiber.map c w' = w ∧
      baseChangeSchemeMap f c ⁻¹ᵁ A = baseChangeSchemeMap f c ⁻¹ᵁ B ∧
      (IsIso ((baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_left : A ⊓ B ≤ A))) ∧
        IsIso ((baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_right : A ⊓ B ≤ B)))) ∧
      (baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_left : A ⊓ B ≤ A)) ≫
          preimageSchemeHom f c A ≫ A.ι =
        (baseChangeScheme f W').homOfLE
          ((baseChangeSchemeMap f c).preimage_mono (inf_le_right : A ⊓ B ≤ B)) ≫
          preimageSchemeHom f c B ≫ B.ι := by
  let A := baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u
  let B := baseChangeSchemeMap f b ⁻¹ᵁ
    inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)
  have hxA (t : Fiber f ybar) : pairingPoint f ybar w t ∈ A ↔ t = x :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar x U u w a ha t
  have hxB (t : Fiber f ybar) : pairingPoint f ybar w t ∈ B ↔ t = x :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar x V _ w b hb t
  letI : IsFinite (A.ι ≫ baseChangeToBase f W) :=
    finiteOpen_baseChange_isFinite f a (inverseAmbientOpen f ybar x U u)
      (inverseAmbient_isFinite f ybar x U u)
  letI : IsFinite (B.ι ≫ baseChangeToBase f W) :=
    finiteOpen_baseChange_isFinite f b (inverseAmbientOpen f ybar x V _)
      (inverseAmbient_isFinite f ybar x V _)
  have h : ∀ z : baseChangeScheme f W,
      baseChangeToBase f W z = w.left (default : Spec (.of ybar.K)) →
        (z ∈ A ↔ z ∈ B) := by
    intro z hz
    constructor
    · intro hzA
      have he := finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w A x hxA z hzA hz
      rw [he]
      exact (hxB x).mpr rfl
    · intro hzB
      have he := finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w B x hxB z hzB hz
      rw [he]
      exact (hxA x).mpr rfl

  obtain ⟨W', w', c, hc, he, hcompat⟩ :=
    finiteOpens_commonPointedRestriction f ybar w A B h
  exact ⟨W', w', c, hc, he,
    equalPreimage_intersection_inclusions_isIso (baseChangeSchemeMap f c) A B he,
    hcompat⟩

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Two maps to an unramified target that agree at the marked lift agree over a
base neighbourhood when their common source is finite with a singleton marked fibre. -/
theorem FiniteSupport.finite_homs_eq_near_fiber {T S Z Q : Scheme.{u}} (p : T ⟶ S) [IsFinite p]
    {K : Type u} [Field K] (v : Spec (.of K) ⟶ S) (t : T)
    (ht : ∀ t' : T, p t' = v (default : Spec (.of K)) → t' = t)
    (e : Q ⟶ Z) [FormallyUnramified e] [LocallyOfFiniteType e]
    (a b : T ⟶ Q) (hab : a ≫ e = b ≫ e)
    (l : Spec (.of K) ⟶ T) (hlt : l default = t) (hlab : l ≫ a = l ≫ b) :
    ∃ O : S.Opens, v (default : Spec (.of K)) ∈ O ∧
      ∀ {R : Scheme.{u}} (k : R ⟶ T), (∀ r : R, p (k r) ∈ O) → k ≫ a = k ≫ b := by
  let d := pullback.diagonal e
  let j := pullback.lift a b hab
  let E : T.Opens := j ⁻¹ᵁ d.opensRange
  have he : l ≫ j = (l ≫ a) ≫ d := by
    apply pullback.hom_ext
    · simp [j, d]
    · simpa [j, d] using hlab.symm
  have htE : t ∈ E := by
    rw [← hlt]
    change (l ≫ j) default ∈ Set.range d
    rw [he, Scheme.Hom.comp_apply]
    exact ⟨(l ≫ a) default, rfl⟩
  let bad : Set S := p '' (E : Set T)ᶜ
  have hbad : IsClosed bad := p.isClosedMap _ E.isOpen.isClosed_compl
  let O : S.Opens := ⟨badᶜ, hbad.isOpen_compl⟩
  refine ⟨O, ?_, ?_⟩
  · rintro ⟨z, hz, hp⟩
    apply hz
    rw [ht z hp]
    exact htE
  · intro R k hk
    have hkj : Set.range (k ≫ j) ⊆ Set.range d := by
      rintro _ ⟨r, rfl⟩
      by_contra hr
      exact hk r ⟨k r, hr, rfl⟩
    let m := IsOpenImmersion.lift d (k ≫ j) hkj
    have hm : m ≫ d = k ≫ j := IsOpenImmersion.lift_fac d (k ≫ j) hkj
    calc
      k ≫ a = (m ≫ d) ≫ pullback.fst e e := by simp [hm, j]
      _ = m := by simp [d]
      _ = (m ≫ d) ≫ pullback.snd e e := by simp [d]
      _ = k ≫ b := by simp [hm, j]


set_option backward.isDefEq.respectTransparency false in
/-- Any lift to a pointed pullback of the inverse ambient recovers the original
marked lift to the source neighbourhood. -/
private theorem inverseAmbient_pullback_marked
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) {W : Y.Etale}
    (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u)
    (l : Spec (.of ybar.K) ⟶
      (baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u).toScheme)
    (hl : l ≫ (baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u).ι =
      pairingSchemeHom f ybar w x) :
    l ≫ preimageSchemeHom f a (inverseAmbientOpen f ybar x U u) ≫
      inverseAmbientToUScheme f ybar x U u = u.left := by
  obtain ⟨l₀, hlU, hlι⟩ := inverseSupportTerm_markedLift f ybar x U u
  have he : l ≫ preimageSchemeHom f a (inverseAmbientOpen f ybar x U u) = l₀ := by
    apply (cancel_mono (inverseAmbientOpen f ybar x U u).ι).mp
    rw [Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
      ← Category.assoc, hl, pairingSchemeHom_baseChange, ha]
    exact hlι.symm
  rw [← Category.assoc, he]
  exact hlU

set_option backward.isDefEq.respectTransparency false in
/-- After synchronizing the finite ambient opens, the open diagonal of the source
étale neighbourhood gives a further pointed shrinking where the two maps to that
neighbourhood agree. Hence the actual supported sections, and their presheaf
classes, agree. All existence witnesses are consumed only inside proofs. -/
private theorem inverseSupportTerm_commonAmbientRefinement
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    {U V : X.Etale} (g : U ⟶ V)
    (u : (toSmallEtalePoint x.point).fiber.obj U) (s : F.1.obj (op V))
    (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (b : W ⟶ inverseBaseEtale f ybar x V ((toSmallEtalePoint x.point).fiber.map g u))
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u)
    (hb : (toSmallEtalePoint ybar).fiber.map b w =
      inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)) :
    ∃ (W' : Y.Etale) (w' : (toSmallEtalePoint ybar).fiber.obj W') (c : W' ⟶ W),
      (toSmallEtalePoint ybar).fiber.map c w' = w ∧
      ((lowerShriekPresheaf f).obj F).map c.op
          (((lowerShriekPresheaf f).obj F).map a.op
            (ofTerm f F _ (inverseSupportTerm f ybar F x U u (F.1.map g.op s)))) =
        ((lowerShriekPresheaf f).obj F).map c.op
          (((lowerShriekPresheaf f).obj F).map b.op
            (ofTerm f F _ (inverseSupportTerm f ybar F x V
              ((toSmallEtalePoint x.point).fiber.map g u) s))) := by
  have hU : pairingPoint f ybar w x ∈
      (Admissible.pullback f a (Admissible.ofTerm f
        (inverseSupportTerm f ybar F x U u (F.1.map g.op s)))).ambient := by
    change baseChangeSchemeMap f a (pairingPoint f ybar w x) ∈
      (inverseAmbientOpen f ybar x U u : Set _)
    rw [pairingPoint_baseChange, ha]
    exact inverseSupportTerm_pairing_mem f ybar x U u
  have hV : pairingPoint f ybar w x ∈
      (Admissible.pullback f b (Admissible.ofTerm f
        (inverseSupportTerm f ybar F x V
          ((toSmallEtalePoint x.point).fiber.map g u) s))).ambient := by
    change baseChangeSchemeMap f b (pairingPoint f ybar w x) ∈
      (inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u) : Set _)
    rw [pairingPoint_baseChange, hb]
    exact inverseSupportTerm_pairing_mem f ybar x V _
  have hmarked := (inverseSupportTerm_restriction_supportGerm f ybar F x U u
    (F.1.map g.op s) w a ha hU).trans
      (((toSmallEtalePoint x.point).toPresheafFiber_w_apply g u F.1 s).trans
        (inverseSupportTerm_restriction_supportGerm f ybar F x V
          ((toSmallEtalePoint x.point).fiber.map g u) s w b hb hV).symm)
  obtain ⟨W', w', c, hc, hAmbients, hIsos, hrestrictions⟩ :=
    inverseSupportTerm_commonAmbientGeometry f ybar x g u W w a b ha hb
  let ca := c ≫ a
  let cb := c ≫ b
  have hca : (toSmallEtalePoint ybar).fiber.map ca w' = inverseBaseLift f ybar x U u := by
    simpa only [ca, Functor.map_comp, types_comp_apply, hc] using ha
  have hcb : (toSmallEtalePoint ybar).fiber.map cb w' =
      inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u) := by
    simpa only [cb, Functor.map_comp, types_comp_apply, hc] using hb
  let tA := inverseSupportTerm f ybar F x U u (F.1.map g.op s)
  let tB := inverseSupportTerm f ybar F x V ((toSmallEtalePoint x.point).fiber.map g u) s
  let A₀ := Admissible.ofTerm f tA
  let B₀ := Admissible.ofTerm f tB
  let A := Admissible.pullback f ca A₀
  let B := Admissible.pullback f cb B₀
  have hAA : A.ambient = baseChangeSchemeMap f c ⁻¹ᵁ
      (baseChangeSchemeMap f a ⁻¹ᵁ inverseAmbientOpen f ybar x U u) := by
    ext z
    change baseChangeSchemeMap f ca z ∈ inverseAmbientOpen f ybar x U u ↔ _
    simp only [ca, baseChangeSchemeMap_comp, Scheme.Hom.comp_apply]
    rfl
  have hBB : B.ambient = baseChangeSchemeMap f c ⁻¹ᵁ
      (baseChangeSchemeMap f b ⁻¹ᵁ
        inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)) := by
    ext z
    change baseChangeSchemeMap f cb z ∈
      inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u) ↔ _
    simp only [cb, baseChangeSchemeMap_comp, Scheme.Hom.comp_apply]
    rfl
  have he : A.ambient = B.ambient := hAA.trans (hAmbients.trans hBB.symm)
  have hfullA (z : baseChangeScheme f W') : z ∈ (A.subset : Set _) ↔ z ∈ A.ambient := by
    change baseChangeSchemeMap f ca z ∈ Set.range (inverseAmbientOpen f ybar x U u).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hfullB (z : baseChangeScheme f W') : z ∈ (B.subset : Set _) ↔ z ∈ B.ambient := by
    change baseChangeSchemeMap f cb z ∈ Set.range
      (inverseAmbientOpen f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hAB : A ≤ B := (Admissible.le_iff f A B).mpr
    ⟨fun z hz ↦ (hfullB z).mpr (he ▸ (hfullA z).mp hz), he.symm.le⟩
  let mA : ambientEtale f B ⟶ V :=
    homOfLE (baseChangeToSource f W') he.symm.le ≫
      preimageHom f ca A₀.ambient ≫ inverseAmbientToU f ybar x U u ≫ g
  let mB : ambientEtale f B ⟶ V :=
    preimageHom f cb B₀.ambient ≫
      inverseAmbientToU f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)
  have hxB : pairingPoint f ybar w' x ∈ B.ambient :=
    (inverseAmbientOpen_pullback_pairing_mem_iff f ybar x V _ w' cb hcb x).mpr rfl
  let l := ambientOpenLift f ybar w' B x hxB
  have hl : l ≫ B.ambient.ι = pairingSchemeHom f ybar w' x :=
    IsOpenImmersion.lift_fac _ _ _
  have hmarkedMaps : l ≫ mA.left = l ≫ mB.left := by
    have hleft := inverseAmbient_pullback_marked f ybar x U u w' ca hca
      (l ≫ (baseChangeScheme f W').homOfLE he.symm.le) (by
        rw [Category.assoc, Scheme.homOfLE_ι]
        exact hl)
    have hright := inverseAmbient_pullback_marked f ybar x V
      ((toSmallEtalePoint x.point).fiber.map g u) w' cb hcb l hl
    change l ≫ (baseChangeScheme f W').homOfLE he.symm.le ≫
        preimageSchemeHom f ca A₀.ambient ≫ inverseAmbientToUScheme f ybar x U u ≫ g.left =
      l ≫ preimageSchemeHom f cb B₀.ambient ≫
        inverseAmbientToUScheme f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)
    calc
      _ = u.left ≫ g.left := by
        have hleft' := congrArg (fun k ↦ k ≫ g.left) hleft
        simp only [Category.assoc] at hleft'
        exact hleft'
      _ = _ := hright.symm
  let p : B.ambient.toScheme ⟶ W'.left := B.ambient.ι ≫ baseChangeToBase f W'
  letI : IsFinite p := finiteOpen_baseChange_isFinite f cb B₀.ambient
    (inverseAmbient_isFinite f ybar x V _)
  let t : B.ambient := ⟨pairingPoint f ybar w' x, hxB⟩
  have hsingle (z : B.ambient) (hz : p z = w'.left (default : Spec (.of ybar.K))) : z = t := by
    apply Subtype.ext
    exact finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w' B.ambient x
      (inverseAmbientOpen_pullback_pairing_mem_iff f ybar x V _ w' cb hcb) z.val z.property hz
  have hlt : l default = t := by
    apply B.ambient.ι.injective
    change (l ≫ B.ambient.ι) default = pairingSchemeHom f ybar w' x default
    rw [hl]
  let hV := AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp V.prop
  letI : FormallyUnramified V.hom := hV.2.1
  letI : LocallyOfFiniteType V.hom :=
    @AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ V.hom hV.2.2
  obtain ⟨O, hwO, hO⟩ := finite_homs_eq_near_fiber p w'.left t hsingle V.hom
    mA.left mB.left (mA.w.trans mB.w.symm) l hlt hmarkedMaps
  let W'' : Y.Etale := Etale.mk (O.ι ≫ W'.hom)
  let d : W'' ⟶ W' := MorphismProperty.Over.homMk O.ι rfl
  let lbase : Spec (.of ybar.K) ⟶ O.toScheme :=
    O.instIsOpenImmersionι.lift O.ι w'.left (by
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨w'.left z, ?_⟩, rfl⟩
      rw [Subsingleton.elim z (default : Spec (.of ybar.K))]
      exact hwO)
  have hlbase : lbase ≫ O.ι = w'.left := IsOpenImmersion.lift_fac _ _ _
  let w'' : (toSmallEtalePoint ybar).fiber.obj W'' :=
    CategoryTheory.Over.homMk lbase (by
      change lbase ≫ (O.ι ≫ W'.hom) = ybar.hom
      rw [← Category.assoc, hlbase]
      exact CategoryTheory.Over.w w')
  have hd : (toSmallEtalePoint ybar).fiber.map d w'' = w' := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact hlbase
  have hmaps : preimageHom f d B.ambient ≫ mA = preimageHom f d B.ambient ≫ mB := by
    apply MorphismProperty.Over.Hom.ext
    apply hO
    intro z
    have hp : baseChangeSchemeMap f d ≫ baseChangeToBase f W' =
        baseChangeToBase f W'' ≫ O.ι := pullback.lift_fst _ _ _
    change (preimageSchemeHom f d B.ambient ≫ B.ambient.ι ≫ baseChangeToBase f W') z ∈ O
    rw [← Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac, Category.assoc, hp]
    exact (baseChangeToBase f W'' ((baseChangeSchemeMap f d ⁻¹ᵁ B.ambient).ι z)).property
  let σA : sections f F A := (restriction f F ca).app A₀ ⟨tA.sec, tA.mem_sectionsSupportedIn⟩
  let σB : sections f F B := (restriction f F cb).app B₀ ⟨tB.sec, tB.mem_sectionsSupportedIn⟩
  have hσ : (restriction f F d).app B (sectionsMap f F hAB σA) =
      (restriction f F d).app B σB := by
    apply Subtype.ext
    change F.1.map (preimageHom f d B.ambient).op
        (F.1.map (homOfLE (baseChangeToSource f W') he.symm.le).op
          (F.1.map (preimageHom f ca A₀.ambient).op
            (F.1.map (inverseAmbientToU f ybar x U u).op (F.1.map g.op s)))) =
      F.1.map (preimageHom f d B.ambient).op
        (F.1.map (preimageHom f cb B₀.ambient).op
          (F.1.map (inverseAmbientToU f ybar x V
            ((toSmallEtalePoint x.point).fiber.map g u)).op s))
    have hs := ConcreteCategory.congr_hom (congrArg (fun k ↦ F.1.map k.op) hmaps) s
    simp only [mA, mB, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hs
    exact hs
  have hι : (colimit.ι (diagram f F W') A) σA =
      (colimit.ι (diagram f F W') B) (sectionsMap f F hAB σA) :=
    (ConcreteCategory.congr_hom (colimit.w (diagram f F W') (CategoryTheory.homOfLE hAB)) σA).symm
  have hr : colimit.ι (diagram f F W') B ≫ ((lowerShriekPresheaf f).obj F).map d.op =
      (restriction f F d).app B ≫
        colimit.ι (diagram f F W'') (Admissible.pullback f d B) := by
    simp only [lowerShriekPresheaf, ι_colimMap_assoc, colimit.ι_pre]
    rfl
  have hclasses : ((lowerShriekPresheaf f).obj F).map d.op
      ((colimit.ι (diagram f F W') A) σA) =
    ((lowerShriekPresheaf f).obj F).map d.op ((colimit.ι (diagram f F W') B) σB) := by
    rw [hι]
    exact (ConcreteCategory.congr_hom hr (sectionsMap f F hAB σA)).trans
      ((congrArg (colimit.ι (diagram f F W'') (Admissible.pullback f d B)) hσ).trans
        (ConcreteCategory.congr_hom hr σB).symm)
  refine ⟨W'', w'', d ≫ c, ?_, ?_⟩
  · simpa only [Functor.map_comp, types_comp_apply, hd] using hc
  · have hleft := inverseSupportTerm_restriction f ybar F x U u (F.1.map g.op s) ca
    have hright := inverseSupportTerm_restriction f ybar F x V
      ((toSmallEtalePoint x.point).fiber.map g u) s cb
    rw [← hleft, ← hright] at hclasses
    simpa only [ca, cb, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hclasses

/-- On a common pointed étale refinement, the two inverse representatives agree
in the finite-support presheaf, before taking their target germs. -/
theorem inverseSupportTerm_commonRefinement
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    {U V : X.Etale} (g : U ⟶ V)
    (u : (toSmallEtalePoint x.point).fiber.obj U) (s : F.1.obj (op V)) :
    ∃ (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W)
      (a : W ⟶ inverseBaseEtale f ybar x U u)
      (b : W ⟶ inverseBaseEtale f ybar x V ((toSmallEtalePoint x.point).fiber.map g u)),
      (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u ∧
      (toSmallEtalePoint ybar).fiber.map b w =
        inverseBaseLift f ybar x V ((toSmallEtalePoint x.point).fiber.map g u) ∧
      ((lowerShriekPresheaf f).obj F).map a.op
          (ofTerm f F _ (inverseSupportTerm f ybar F x U u (F.1.map g.op s))) =
        ((lowerShriekPresheaf f).obj F).map b.op
          (ofTerm f F _ (inverseSupportTerm f ybar F x V
            ((toSmallEtalePoint x.point).fiber.map g u) s)) := by
  obtain ⟨W, w, a, b, ha, hb⟩ := inverseBaseEtale_commonRefinement f ybar x g u
  obtain ⟨W', w', c, hc, hs⟩ :=
    inverseSupportTerm_commonAmbientRefinement f ybar F x g u s W w a b ha hb
  refine ⟨W', w', c ≫ a, c ≫ b, ?_, ?_, ?_⟩
  · simpa only [Functor.map_comp, types_comp_apply, hc] using ha
  · simpa only [Functor.map_comp, types_comp_apply, hc] using hb
  · simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hs

/-- The explicit section maps respect actual pointed neighbourhood morphisms.
The proof uses equality of representatives on a common refinement. -/
private theorem stalkToLowerShriekPresheafFiber_sectionHom_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    {U V : X.Etale} (g : U ⟶ V)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    F.1.map g.op ≫ stalkToLowerShriekPresheafFiber_sectionHom f ybar F x U u =
      stalkToLowerShriekPresheafFiber_sectionHom f ybar F x V
        ((toSmallEtalePoint x.point).fiber.map g u) := by
  apply ConcreteCategory.hom_ext
  intro s
  obtain ⟨W, w, a, b, ha, hb, hs⟩ :=
    inverseSupportTerm_commonRefinement f ybar F x g u s
  have hleft := (toSmallEtalePoint ybar).toPresheafFiber_w_apply a w
    ((lowerShriekPresheaf f).obj F)
    (ofTerm f F _ (inverseSupportTerm f ybar F x U u (F.1.map g.op s)))
  have hright := (toSmallEtalePoint ybar).toPresheafFiber_w_apply b w
    ((lowerShriekPresheaf f).obj F)
    (ofTerm f F _ (inverseSupportTerm f ybar F x V
      ((toSmallEtalePoint x.point).fiber.map g u) s))
  rw [ha] at hleft
  rw [hb] at hright
  exact hleft.symm.trans ((congrArg
    ((toSmallEtalePoint ybar).toPresheafFiber W w ((lowerShriekPresheaf f).obj F))
    hs).trans hright)

/-- The stalk map `F_x̄ ⟶ (f_{p!} F)_ȳ` sending a germ on an étale neighbourhood
of `x̄` to the germ of the corresponding finite-support pair. -/
@[no_expose]
def stalkToLowerShriekPresheafFiber
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    (toSmallEtalePoint x.point).sheafFiber.obj F ⟶
      (toSmallEtalePoint ybar).presheafFiber.obj ((lowerShriekPresheaf f).obj F) :=
  (toSmallEtalePoint x.point).presheafFiberDesc
    (stalkToLowerShriekPresheafFiber_sectionHom f ybar F x)
    (fun _ _ g u ↦ stalkToLowerShriekPresheafFiber_sectionHom_naturality f ybar F x g u)

/-- The germ of a section on an étale neighbourhood of `x̄` is sent to the germ of
the corresponding finite-support pair on the twice-shrunk neighbourhood. -/
theorem stalkToLowerShriekPresheafFiber_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    stalkToLowerShriekPresheafFiber f ybar F x
        ((toSmallEtalePoint x.point).toPresheafFiber U u F.1 s) =
      (toSmallEtalePoint ybar).toPresheafFiber
        (inverseBaseEtale f ybar x U u)
        (inverseBaseLift f ybar x U u)
        ((lowerShriekPresheaf f).obj F)
        (ofTerm f F (inverseBaseEtale f ybar x U u)
          (inverseSupportTerm f ybar F x U u s)) :=
  by
    exact ConcreteCategory.congr_hom
      ((toSmallEtalePoint x.point).toPresheafFiber_presheafFiberDesc _ _ U u) s

set_option backward.isDefEq.respectTransparency false in
/-- A coefficient morphism sends the inverse representative to the representative
of the image section, on exactly the same finite-support chart. -/
theorem inverseSupportTerm_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) (s : F.1.obj (op U)) :
    ((lowerShriekPresheaf f).map φ).app (op (inverseBaseEtale f ybar x U u))
        (ofTerm f F _ (inverseSupportTerm f ybar F x U u s)) =
      ofTerm f G _ (inverseSupportTerm f ybar G x U u (φ.hom.app (op U) s)) := by
  let A := Admissible.ofTerm f (inverseSupportTerm f ybar F x U u 0)
  let σ : sections f F A :=
    ⟨(inverseSupportTerm f ybar F x U u s).sec,
      (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩
  let τ : sections f G A :=
    ⟨(inverseSupportTerm f ybar G x U u (φ.hom.app (op U) s)).sec,
      (inverseSupportTerm f ybar G x U u (φ.hom.app (op U) s)).mem_sectionsSupportedIn⟩
  change (colimit.ι (diagram f F _) A ≫ colimMap (mapDiagram f φ _)) σ =
    (colimit.ι (diagram f G _) A) τ
  rw [ι_colimMap]
  change (colimit.ι (diagram f G _) A) ((mapDiagram f φ _).app A σ) = _
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (φ.hom.naturality (inverseAmbientToU f ybar x U u).op) s

set_option backward.isDefEq.respectTransparency false in
/-- The explicit maps on sections are natural in the coefficient sheaf. -/
private theorem stalkToLowerShriekPresheafFiber_sectionHom_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    φ.hom.app (op U) ≫ stalkToLowerShriekPresheafFiber_sectionHom f ybar G x U u =
      stalkToLowerShriekPresheafFiber_sectionHom f ybar F x U u ≫
        (toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheaf f).map φ) := by
  apply ConcreteCategory.hom_ext
  intro s
  change (toSmallEtalePoint ybar).toPresheafFiber
      (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
      ((lowerShriekPresheaf f).obj G)
      (ofTerm f G _ (inverseSupportTerm f ybar G x U u (φ.hom.app (op U) s))) =
    (toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheaf f).map φ)
      ((toSmallEtalePoint ybar).toPresheafFiber
        (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
        ((lowerShriekPresheaf f).obj F)
        (ofTerm f F _ (inverseSupportTerm f ybar F x U u s)))
  rw [toPresheafFiber_naturality_apply, inverseSupportTerm_map]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of each inverse stalk summand in the coefficient sheaf. -/
private theorem stalkToLowerShriekPresheafFiber_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (x : Fiber f ybar) :
    (toSmallEtalePoint x.point).sheafFiber.map φ ≫
        stalkToLowerShriekPresheafFiber f ybar G x =
      stalkToLowerShriekPresheafFiber f ybar F x ≫
        (toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheaf f).map φ) := by
  apply (toSmallEtalePoint x.point).presheafFiber_hom_ext
  intro U u
  change (toSmallEtalePoint x.point).toPresheafFiber U u F.1 ≫
      ((toSmallEtalePoint x.point).presheafFiber.map φ.hom ≫ _) = _
  rw [← Category.assoc, toPresheafFiber_naturality, Category.assoc]
  simp only [stalkToLowerShriekPresheafFiber,
    toPresheafFiber_presheafFiberDesc, toPresheafFiber_presheafFiberDesc_assoc]
  exact stalkToLowerShriekPresheafFiber_sectionHom_map f ybar φ x U u

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse comparison `⊕_{f(x̄)=ȳ} F_x̄ ⟶ (f_{p!} F)_ȳ`. -/
def lowerShriekPresheafStalkComparisonInv :
    abelianStalkCoproduct f ybar ⟶
      lowerShriekPresheaf f ⋙ (toSmallEtalePoint ybar).presheafFiber where
  app F :=
    Sigma.desc fun x : Fiber f ybar ↦
      stalkToLowerShriekPresheafFiber f ybar F x
  naturality := by
    intro F G φ
    apply Sigma.hom_ext
    intro x
    change Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
      (Limits.Sigma.map (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.map φ) ≫ Sigma.desc _) =
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
      (Sigma.desc fun x ↦ stalkToLowerShriekPresheafFiber f ybar F x) ≫
        (toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheaf f).map φ)
    rw [← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_desc]
    rw [Sigma.ι_desc_assoc]
    exact stalkToLowerShriekPresheafFiber_map f ybar φ x

/-- Evaluating the inverse comparison at an abelian étale sheaf. -/
theorem lowerShriekPresheafStalkComparisonInv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriekPresheafStalkComparisonInv f ybar).app F =
      Sigma.desc fun x : Fiber f ybar ↦
        stalkToLowerShriekPresheafFiber f ybar F x :=
  rfl

/-- The inverse comparison restricts on each coproduct summand to its stalk map. -/
@[reassoc (attr := simp)]
theorem lowerShriekPresheafStalkComparisonInv_ι
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
      (lowerShriekPresheafStalkComparisonInv f ybar).app F =
        stalkToLowerShriekPresheafFiber f ybar F x :=
  Sigma.ι_desc _ _

/-- The germ of a finite-support pair at an étale neighbourhood of `ȳ` is sent
to the finite sum of the germs of its section at geometric points of the
support over `ȳ`. -/
theorem lowerShriekPresheafStalkComparison_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (t : FiniteSupportTerm f F V) :
    (lowerShriekPresheafStalkComparison f ybar).app F
        ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
          (ofTerm f F V t)) =
      supportToCoproduct f ybar F v (Admissible.ofTerm f t)
        ⟨t.sec, t.mem_sectionsSupportedIn⟩ := by
  have hg := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc
      (fun V v ↦ lowerShriekPresheafToCoproduct f ybar F v)
      (fun _ _ g v ↦ lowerShriekPresheafToCoproduct_naturality f ybar F g v) V v)
    (ofTerm f F V t)
  change (lowerShriekPresheafStalkComparison f ybar).app F
    ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      (ofTerm f F V t)) = lowerShriekPresheafToCoproduct f ybar F v (ofTerm f F V t) at hg
  rw [hg]
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (supportToCoproductCocone f ybar F v) (Admissible.ofTerm f t))
    ⟨t.sec, t.mem_sectionsSupportedIn⟩

/-- Supported germ sums commute with enlarging the support. -/
@[reassoc]
theorem supportToCoproduct_supportMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    {A B : Admissible f V} (h : A ≤ B) :
    sectionsMap f F h ≫ supportToCoproduct f ybar F v B =
      supportToCoproduct f ybar F v A :=
  supportToCoproduct_sectionsMap f ybar F v h

set_option backward.isDefEq.respectTransparency false in
/-- The supported-colimit comparison on a specified coprojection. -/
@[reassoc]
theorem lowerShriekPresheafToCoproduct_coprojection
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) :
    colimit.ι (diagram f F V) A ≫
      lowerShriekPresheafToCoproduct f ybar F v =
        supportToCoproduct f ybar F v A :=
  colimit.ι_desc (supportToCoproductCocone f ybar F v) A

/-- The inverse chart has exactly the marked same-field geometric lift over
`ȳ`. This is the geometric singleton statement, including uniqueness of the
residue-field embedding, rather than just uniqueness of the underlying point. -/
private theorem inverseSupportTerm_supportOverFinset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    supportOverFinset f ybar (inverseBaseLift f ybar x U u)
      (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)) = {x} := by
  classical
  ext z
  rw [mem_supportOverFinset_iff, Finset.mem_singleton]
  change pairingPoint f ybar (inverseBaseLift f ybar x U u) z ∈
    Set.range (inverseAmbientOpen f ybar x U u).ι ↔ z = x
  rw [Scheme.Opens.range_ι]
  exact inverseAmbientOpen_pairing_mem_iff f ybar x U u z

/-- The constructed inverse chart has one same-field geometric lift in
its support fibre. This exposes the singleton property used by zero extension. -/
theorem inverseSupportTerm_supportGermPoints
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.obj.obj (op U)) :
    supportGermPoints f ybar (inverseBaseLift f ybar x U u)
      (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s)) = {x} :=
  inverseSupportTerm_supportOverFinset f ybar F x U u s

set_option backward.isDefEq.respectTransparency false in
/-- Comparing the inverse representative recovers the original germ in its
specified coproduct summand. -/
private theorem inverseSupportTerm_comparison
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    supportToCoproduct f ybar F (inverseBaseLift f ybar x U u)
        (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))
        ⟨(inverseSupportTerm f ybar F x U u s).sec,
          (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩ =
      (Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x)
        ((toSmallEtalePoint x.point).toPresheafFiber U u F.1 s) := by
  classical
  rw [supportToCoproduct_apply_eq_sum,
    inverseSupportTerm_supportOverFinset, Finset.sum_singleton]
  rw [supportGermOrZero_apply_of_mem f ybar F _ _ x
    (inverseSupportTerm_pairing_mem f ybar x U u)]
  rw [inverseSupportTerm_supportGerm]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison after the inverse stalk map is the canonical coproduct
injection. The proof reduces arbitrary stalk elements to section germs. -/
@[reassoc]
theorem stalkToLowerShriekPresheafFiber_comp_comparison
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    stalkToLowerShriekPresheafFiber f ybar F x ≫
        (lowerShriekPresheafStalkComparison f ybar).app F =
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x := by
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨U, u, s, rfl⟩ :=
    (toSmallEtalePoint x.point).toPresheafFiber_jointly_surjective (P := F.1) t
  change (lowerShriekPresheafStalkComparison f ybar).app F
    (stalkToLowerShriekPresheafFiber f ybar F x
      ((toSmallEtalePoint x.point).toPresheafFiber U u F.1 s)) = _
  rw [stalkToLowerShriekPresheafFiber_germ,
    lowerShriekPresheafStalkComparison_germ, inverseSupportTerm_comparison]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The composite on the coproduct side is the identity, by the computation
on each stalk summand. -/
theorem lowerShriekPresheafStalkComparison_inv_hom_id :
    lowerShriekPresheafStalkComparisonInv f ybar ≫
        lowerShriekPresheafStalkComparison f ybar = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  simp only [NatTrans.comp_app, NatTrans.id_app]
  apply Sigma.hom_ext
  intro x
  change Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
    ((lowerShriekPresheafStalkComparisonInv f ybar).app F ≫
      (lowerShriekPresheafStalkComparison f ybar).app F) = _
  rw [← Category.assoc, lowerShriekPresheafStalkComparisonInv_ι]
  refine (stalkToLowerShriekPresheafFiber_comp_comparison f ybar F x).trans ?_
  simpa only [abelianStalkCoproduct_obj] using
    (Category.comp_id (Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x)).symm

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- A zero germ is represented on the largest Zariski vanishing open.
This statement uses the specified lift, so no change of geometric point or
choice of residue-field embedding is involved. -/
theorem FiniteSupport.pointGerm_eq_zero_iff_mem_largestVanishingOpen
    (sbar : GeometricPoint X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.Etale) (u : (toSmallEtalePoint sbar).fiber.obj U) (σ : F.1.obj (op U)) :
    (toSmallEtalePoint sbar).toPresheafFiber U u F.1 σ = 0 ↔
      u.left (default : Spec (.of sbar.K)) ∈ largestVanishingOpen F U σ := by
  constructor
  · intro hz
    have he := (toSmallEtalePoint sbar).toPresheafFiber_eq_iff' U u σ
      (0 : F.1.obj (op U))
    obtain ⟨V, g, v, hv, hs⟩ := he.mp (hz.trans (map_zero _).symm)
    have hs' : F.1.map g.op σ = 0 := hs.trans (map_zero _)
    have hrange := (restrict_eq_zero_iff_image_subset F U σ _
      (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) g).mp hs'
    have hl : v.left ≫ g.left = u.left := congrArg (fun k ↦ k.left) hv
    rw [← hl, Scheme.Hom.comp_apply]
    exact hrange ⟨_, rfl⟩
  · exact pointGerm_eq_zero_of_mem_largestVanishingOpen sbar F U u σ

omit fQuasiFinite fLocallyFiniteType in
/-- For a closed map, an open containing a fibre contains the full inverse
image of some neighbourhood of that base point. In particular this applies
to finite morphisms, without a separation assumption on any ambient scheme. -/
theorem FiniteSupport.exists_open_preimage_le_of_fiber_subset
    {T S : Scheme.{u}} (p : T ⟶ S) (hp : IsClosedMap p) (s : S)
    (W : T.Opens) (hW : ∀ t : T, p t = s → t ∈ W) :
    ∃ O : S.Opens, s ∈ O ∧ p ⁻¹ᵁ O ≤ W := by
  let E : Set S := p '' (W : Set T)ᶜ
  have hE : IsClosed E := hp _ W.isOpen.isClosed_compl
  refine ⟨⟨Eᶜ, hE.isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨t, ht, hs⟩
    exact ht (hW t hs)
  · intro t ht
    by_contra hn
    exact ht ⟨t, hn, rfl⟩

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- On a finite chart with a singleton distinguished fibre, a zero germ
becomes the zero section after shrinking the base. The conclusion covers
every restriction whose image lies over that same base neighbourhood. -/
theorem FiniteSupport.finite_section_eq_zero_near_fiber
    (sbar : GeometricPoint X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.Etale) (u : (toSmallEtalePoint sbar).fiber.obj U)
    {S : Scheme.{u}} (p : U.left ⟶ S) [IsFinite p]
    (σ : F.1.obj (op U))
    (hfiber : ∀ z : U.left,
      p z = p (u.left (default : Spec (.of sbar.K))) →
        z = u.left (default : Spec (.of sbar.K)))
    (hz : (toSmallEtalePoint sbar).toPresheafFiber U u F.1 σ = 0) :
    ∃ O : S.Opens, p (u.left (default : Spec (.of sbar.K))) ∈ O ∧
      ∀ {V : X.Etale} (g : V ⟶ U),
        (∀ z : V.left, p (g.left z) ∈ O) → F.1.map g.op σ = 0 := by
  have hu := (pointGerm_eq_zero_iff_mem_largestVanishingOpen sbar F U u σ).mp hz
  obtain ⟨O, hs, hO⟩ := exists_open_preimage_le_of_fiber_subset p p.isClosedMap
    (p (u.left (default : Spec (.of sbar.K)))) (largestVanishingOpen F U σ)
    (fun z hz ↦ (hfiber z hz).symm ▸ hu)
  refine ⟨O, hs, ?_⟩
  intro V g hg
  apply (restrict_eq_zero_iff_image_subset F U σ _
    (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) g).mpr
  rintro _ ⟨z, rfl⟩
  exact hO (hg z)

omit fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- The last local-vanishing step in the injectivity argument for 0F6P.
Once a representative has a finite ambient chart with singleton fibre, its
zero germ implies that its class in the finite-support stalk is zero. -/
theorem FiniteSupport.supported_germ_eq_zero_of_finite_singleton
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    [IsFinite (A.ambient.ι ≫ baseChangeToBase f V)]
    (x : Fiber f ybar)
    (u : (toSmallEtalePoint x.point).fiber.obj (supportGermEtale f A))
    (hu : u.left ≫ (A.ambient.ι ≫ baseChangeToBase f V) = v.left)
    (hfiber : ∀ z : A.ambient,
      (A.ambient.ι ≫ baseChangeToBase f V) z =
        (A.ambient.ι ≫ baseChangeToBase f V)
          (u.left (default : Spec (.of ybar.K))) →
        z = u.left (default : Spec (.of ybar.K)))
    (σ : sections f F A)
    (hz : (toSmallEtalePoint x.point).toPresheafFiber (supportGermEtale f A) u F.1 σ.val = 0) :
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      ((colimit.ι (diagram f F V) A) σ) = 0 := by
  let p := A.ambient.ι ≫ baseChangeToBase f V
  have hpoint : p (u.left (default : Spec (.of ybar.K))) =
      v.left (default : Spec (.of ybar.K)) :=
    congrArg (fun k : Spec (.of ybar.K) ⟶ V.left ↦ k default) hu
  obtain ⟨O, hvO, hO⟩ := finite_section_eq_zero_near_fiber x.point F
    (supportGermEtale f A) u p σ.val hfiber hz
  have hvO' : v.left (default : Spec (.of ybar.K)) ∈ O := hpoint ▸ hvO
  let W : Y.Etale := Etale.mk (O.ι ≫ V.hom)
  let a : W ⟶ V := MorphismProperty.Over.homMk O.ι rfl
  let l : Spec (.of ybar.K) ⟶ O.toScheme := IsOpenImmersion.lift O.ι v.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : (z : Spec (.of ybar.K)) = default := Subsingleton.elim _ _
    rw [hz]
    exact hvO')
  have hlbase : l ≫ O.ι = v.left := IsOpenImmersion.lift_fac _ _ _
  let w : (toSmallEtalePoint ybar).fiber.obj W := CategoryTheory.Over.homMk l (by
    change l ≫ (O.ι ≫ V.hom) = ybar.hom
    rw [← Category.assoc, hlbase]
    exact CategoryTheory.Over.w v)
  have ha : (toSmallEtalePoint ybar).fiber.map a w = v := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact hlbase
  have hs : (restriction f F a).app A σ = 0 := by
    apply Subtype.ext
    apply hO (preimageHom f a A.ambient)
    intro z
    have hbase : baseChangeSchemeMap f a ≫ baseChangeToBase f V =
        baseChangeToBase f W ≫ O.ι := pullback.lift_fst _ _ _
    change (preimageSchemeHom f a A.ambient ≫ A.ambient.ι ≫
      baseChangeToBase f V) z ∈ O
    rw [← Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
      Category.assoc, hbase]
    exact (baseChangeToBase f W ((baseChangeSchemeMap f a ⁻¹ᵁ A.ambient).ι z)).property
  have hr : ((lowerShriekPresheaf f).obj F).map a.op
      ((colimit.ι (diagram f F V) A) σ) = 0 := by
    have h := ConcreteCategory.congr_hom (restriction_colimit_ι f F a A) σ
    change ((lowerShriekPresheaf f).obj F).map a.op
      ((colimit.ι (diagram f F V) A) σ) = _ at h
    exact h.trans ((congrArg (colimit.ι (diagram f F W) (Admissible.pullback f a A)) hs).trans
      (map_zero _))
  have hg := (toSmallEtalePoint ybar).toPresheafFiber_w_apply a w
    ((lowerShriekPresheaf f).obj F) ((colimit.ι (diagram f F V) A) σ)
  rw [ha, hr, map_zero] at hg
  exact hg.symm

omit fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Two supported sections on the same finite singleton chart define the same
finite-support stalk class as soon as their marked germs agree. -/
theorem FiniteSupport.supported_germs_eq_of_finite_singleton
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    [IsFinite (A.ambient.ι ≫ baseChangeToBase f V)]
    (x : Fiber f ybar)
    (u : (toSmallEtalePoint x.point).fiber.obj (supportGermEtale f A))
    (hu : u.left ≫ (A.ambient.ι ≫ baseChangeToBase f V) = v.left)
    (hfiber : ∀ z : A.ambient,
      (A.ambient.ι ≫ baseChangeToBase f V) z =
        (A.ambient.ι ≫ baseChangeToBase f V)
          (u.left (default : Spec (.of ybar.K))) →
        z = u.left (default : Spec (.of ybar.K)))
    (σ τ : sections f F A)
    (heq : (toSmallEtalePoint x.point).toPresheafFiber (supportGermEtale f A) u F.1 σ.val =
      (toSmallEtalePoint x.point).toPresheafFiber (supportGermEtale f A) u F.1 τ.val) :
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      ((colimit.ι (diagram f F V) A) σ) =
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      ((colimit.ι (diagram f F V) A) τ) := by
  have hz : (toSmallEtalePoint x.point).toPresheafFiber
      (supportGermEtale f A) u F.1 (σ - τ).val = 0 := by
    change (toSmallEtalePoint x.point).toPresheafFiber
      (supportGermEtale f A) u F.1 (σ.val - τ.val) = 0
    rw [map_sub, heq, sub_self]
  have h := supported_germ_eq_zero_of_finite_singleton f ybar F v A x u hu hfiber
    (σ - τ) hz
  simpa only [map_sub, sub_eq_zero] using h

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- A section supported on two disjoint closed subsets is a sum of sections
supported on the individual subsets. Both summands are constructed by gluing
specified sections with zero on the complementary opens. -/
theorem FiniteSupport.exists_section_decomposition_of_disjoint_closed_supports
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (Z₁ Z₂ : Set U.left) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (hd : Disjoint Z₁ Z₂) (σ : F.1.obj (op U))
    (hσ : (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z₁ ∪ Z₂) :
    ∃ σ₁ σ₂ : F.1.obj (op U), σ₁ + σ₂ = σ ∧
      (abelianSheafSectionSupport F U σ₁ : Set U.left) ⊆ Z₁ ∧
      (abelianSheafSectionSupport F U σ₂ : Set U.left) ⊆ Z₂ := by
  classical
  let A : U.left.Opens := ⟨Z₂ᶜ, h₂.isOpen_compl⟩
  let B : U.left.Opens := ⟨Z₁ᶜ, h₁.isOpen_compl⟩
  let UA : X.Etale := Etale.mk (A.ι ≫ U.hom)
  let UB : X.Etale := Etale.mk (B.ι ≫ U.hom)
  let a : UA ⟶ U := MorphismProperty.Over.homMk A.ι
  let b : UB ⟶ U := MorphismProperty.Over.homMk B.ι
  let obj : Bool → X.Etale := fun c ↦ if c then UA else UB
  let maps : ∀ c, obj c ⟶ U := fun c ↦ by
    cases c
    · exact b
    · exact a
  have hc : Sieve.ofArrows obj maps ∈ X.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff maps).mpr
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ Z₂
    · exact Set.mem_iUnion.mpr ⟨false, ⟨x, fun hx₁ ↦ Set.disjoint_left.mp hd hx₁ hx⟩, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨true, ⟨x, hx⟩, rfl⟩
  let e (V : X.Etale) (s : F.1.obj (op V)) :
      AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op V) :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • s
        map_zero' := zero_zsmul _
        map_add' := fun _ _ ↦ add_zsmul _ _ _ }
  let family : ∀ c, AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op (obj c)) := fun c ↦ by
    cases c
    · exact 0
    · exact e UA (F.1.map a.op σ)
  have hz {V : X.Etale} (g : V ⟶ UA) (h : V ⟶ UB) (w : g ≫ a = h ≫ b) :
      F.1.map g.op (F.1.map a.op σ) = 0 := by
    have hz' : F.1.map (g ≫ a).op σ = 0 := by
      apply (restrict_eq_zero_iff_image_subset F U σ _
        (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) (g ≫ a)).mpr
      rintro _ ⟨z, rfl⟩
      by_contra hn
      have hs := hσ hn
      have he : (g.left z).val = (h.left z).val :=
        congrArg (fun k : V ⟶ U ↦ k.left z) w
      rcases hs with hs | hs
      · exact (h.left z).property (he ▸ hs)
      · exact (g.left z).property hs
    simpa only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] using hz'
  have compat {V : X.Etale} {i j : Bool}
      (g : V ⟶ obj i) (h : V ⟶ obj j) (w : g ≫ maps i = h ≫ maps j) :
      family i ≫ F.1.map g.op = family j ≫ F.1.map h.op := by
    ext n
    cases i <;> cases j
    · simp [family]
    · change V ⟶ UB at g
      change V ⟶ UA at h
      change g ≫ b = h ≫ a at w
      change (F.1.map g.op).hom 0 =
        (F.1.map h.op).hom (n.down • F.1.map a.op σ)
      rw [map_zero, map_zsmul]
      simpa only [smul_zero] using
        (congrArg (fun t ↦ n.down • t) (hz h g w.symm)).symm
    · change V ⟶ UA at g
      change V ⟶ UB at h
      change g ≫ a = h ≫ b at w
      change (F.1.map g.op).hom (n.down • F.1.map a.op σ) =
        (F.1.map h.op).hom 0
      rw [map_zero, map_zsmul]
      simpa only [smul_zero] using congrArg (fun t ↦ n.down • t) (hz g h w)
    · change V ⟶ UA at g h
      change g ≫ a = h ≫ a at w
      change (F.1.map g.op).hom (n.down • F.1.map a.op σ) =
        (F.1.map h.op).hom (n.down • F.1.map a.op σ)
      simp only [map_zsmul]
      have heq := congrArg (fun k : V ⟶ U ↦ F.1.map k.op σ) w
      simp only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] at heq
      exact congrArg (fun t ↦ n.down • t) heq
  let α := F.property.amalgamateOfArrows maps hc family (fun _ _ _ g h w ↦ compat g h w)
  let σ₁ := α (ULift.up 1)
  have hmap (i : Bool) : F.1.map (maps i).op σ₁ = family i (ULift.up 1) :=
    ConcreteCategory.congr_hom
      (Presheaf.IsSheaf.amalgamateOfArrows_map (hP := F.property) maps hc family
        (fun _ _ _ g h w ↦ compat g h w) i) (ULift.up 1)
  have hA : F.1.map a.op σ₁ = F.1.map a.op σ := by
    have h := hmap true
    change F.1.map a.op σ₁ = (1 : ℤ) • F.1.map a.op σ at h
    simpa only [one_zsmul] using h
  have hB : F.1.map b.op σ₁ = 0 := hmap false
  have hs₁ : (abelianSheafSectionSupport F U σ₁ : Set U.left) ⊆ Z₁ := by
    have hzero : vanishesOn F U σ₁ B := hB
    have hle := le_largestVanishingOpen F U σ₁ B hzero
    intro z hz
    by_contra hn
    exact hz (hle hn)
  have hs₂ : (abelianSheafSectionSupport F U (σ - σ₁) : Set U.left) ⊆ Z₂ := by
    have hzero : vanishesOn F U (σ - σ₁) A := by
      change (F.1.map a.op).hom (σ - σ₁) = 0
      rw [map_sub, hA, sub_self]
    have hle := le_largestVanishingOpen F U (σ - σ₁) A hzero
    intro z hz
    by_contra hn
    exact hz (hle hn)
  exact ⟨σ₁, σ - σ₁, by rw [← add_sub_assoc, add_comm σ₁ σ, add_sub_cancel_right], hs₁, hs₂⟩

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Finite disjoint closed support decompositions induce finite additive
section decompositions, with the support of every summand recorded. -/
theorem FiniteSupport.exists_section_decomposition_of_finite_closed_supports
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (n : ℕ) (Z : Fin n → Set U.left) (hclosed : ∀ i, IsClosed (Z i))
    (hd : Pairwise (fun i j ↦ Disjoint (Z i) (Z j))) (σ : F.1.obj (op U))
    (hσ : (abelianSheafSectionSupport F U σ : Set U.left) ⊆ ⋃ i, Z i) :
    ∃ τ : Fin n → F.1.obj (op U), (∑ i, τ i) = σ ∧
      ∀ i, (abelianSheafSectionSupport F U (τ i) : Set U.left) ⊆ Z i := by
  classical
  induction n generalizing σ with
  | zero =>
    have hz : σ = 0 := by
      have h : F.1.map (𝟙 U).op σ = 0 := by
        apply (restrict_eq_zero_iff_image_subset F U σ _
          (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) (𝟙 U)).mpr
        rintro _ ⟨z, rfl⟩
        by_contra hn
        obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hσ hn)
        exact Fin.elim0 i
      have heq := ConcreteCategory.congr_hom (F.1.map_id (op U)) σ
      change F.1.map (𝟙 (op U)) σ = σ at heq
      have h' : F.1.map (𝟙 (op U)) σ = 0 := by simpa only [op_id] using h
      exact heq.symm.trans h' 
    refine ⟨Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hz.symm
  | succ n ih =>
    let R : Set U.left := ⋃ i : Fin n, Z i.succ
    have hR : IsClosed R := isClosed_iUnion_of_finite (fun i ↦ hclosed i.succ)
    have hdisj : Disjoint (Z 0) R := by
      apply Set.disjoint_left.mpr
      intro z hz₀ hzR
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzR
      exact Set.disjoint_left.mp (hd (Ne.symm (Fin.succ_ne_zero i))) hz₀ hi
    have hs : (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z 0 ∪ R := by
      intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hσ hz)
      exact Fin.cases (motive := fun i ↦ z ∈ Z i → z ∈ Z 0 ∪ R)
        (fun h ↦ Or.inl h) (fun j h ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)) i hi
    obtain ⟨σ₀, σR, hsum, hs₀, hsR⟩ :=
      exists_section_decomposition_of_disjoint_closed_supports F U (Z 0) R
        (hclosed 0) hR hdisj σ hs
    have hdtail : Pairwise (fun i j : Fin n ↦ Disjoint (Z i.succ) (Z j.succ)) := by
      intro i j hij
      exact hd (fun he ↦ hij (Fin.succ_injective _ he))
    obtain ⟨τ, hτ, hτsupport⟩ := ih (fun i ↦ Z i.succ) (fun i ↦ hclosed i.succ)
      hdtail σR hsR
    refine ⟨Fin.cases σ₀ τ, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      change σ₀ + ∑ i, τ i = σ
      rw [hτ]
      exact hsum
    · intro i
      exact Fin.cases hs₀ (fun j ↦ hτsupport j) i

omit fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Splitting a finite admissible support into disjoint closed pieces splits
its colimit coprojection into the corresponding finite sum. The summands are
sections on the same ambient open, so the support-enlargement relation applies
before passing to stalks. -/
theorem FiniteSupport.coprojection_eq_sum_of_disjoint_supports
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) (n : ℕ)
    (Z : Fin n → TopologicalSpace.LocallyCloseds (baseChangeScheme f V))
    [∀ i, IsFinite (LocallyClosedReduction.ι (Z i) ≫ baseChangeToBase f V)]
    (hsub : ∀ i, (Z i : Set (baseChangeScheme f V)) ⊆ A.subset)
    (hclosed : ∀ i, IsClosed (A.ambient.ι ⁻¹' (Z i : Set (baseChangeScheme f V))))
    (hd : Pairwise (fun i j ↦ Disjoint (Z i : Set (baseChangeScheme f V)) (Z j : Set _)))
    (hcover : (A.subset : Set (baseChangeScheme f V)) ⊆ ⋃ i, (Z i : Set _)) :
    let B := fun i ↦ Admissible.of f (Z i) A.ambient
      ((hsub i).trans A.subset_le_ambient) (hclosed i)
    ∃ τ : ∀ i, sections f F (B i),
      (∑ i, colimit.ι (diagram f F V) (B i) (τ i)) = colimit.ι (diagram f F V) A σ := by
  let B := fun i ↦ Admissible.of f (Z i) A.ambient
    ((hsub i).trans A.subset_le_ambient) (hclosed i)
  change ∃ τ : ∀ i, sections f F (B i),
    (∑ i, colimit.ι (diagram f F V) (B i) (τ i)) = colimit.ι (diagram f F V) A σ
  let U : X.Etale := Etale.mk (A.ambient.ι ≫ baseChangeToSource f V)
  let S : Fin n → Set U.left := fun i ↦ A.ambient.ι ⁻¹' (Z i : Set (baseChangeScheme f V))
  have hs : (abelianSheafSectionSupport F U σ.val : Set U.left) ⊆ ⋃ i, S i := by
    have hsA : (abelianSheafSectionSupport F U σ.val : Set U.left) ⊆
        A.ambient.ι ⁻¹' (A.subset : Set (baseChangeScheme f V)) :=
      (mem_abelianSheafSectionsSupportedIn_iff F U _ σ.val).mp σ.property
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (hsA hz))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hSdisjoint : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj ↦ Set.disjoint_left.mp (hd hij) hi hj)
  obtain ⟨τ, hτsum, hτsupport⟩ := exists_section_decomposition_of_finite_closed_supports
    F U n S hclosed hSdisjoint σ.val hs
  let τ' : ∀ i, sections f F (B i) := fun i ↦
    ⟨τ i, (mem_abelianSheafSectionsSupportedIn_iff F U (S i) (τ i)).mpr (hτsupport i)⟩
  have hBA (i : Fin n) : B i ≤ A := ⟨hsub i, le_refl _⟩
  have hres (i : Fin n) : (sectionsMap f F (hBA i) (τ' i)).val = τ i := by
    have hk : FiniteSupportColimit.ambientHom f (hBA i) = 𝟙 U := by
      apply MorphismProperty.Over.Hom.ext
      exact Scheme.homOfLE_rfl (baseChangeScheme f V) A.ambient
    change F.1.map (FiniteSupportColimit.ambientHom f (hBA i)).op (τ i) = τ i
    rw [hk]
    change F.1.map (𝟙 U).op (τ i) = τ i
    have h := ConcreteCategory.congr_hom (F.1.map_id (op U)) (τ i)
    change F.1.map (𝟙 (op U)) (τ i) = τ i at h
    simpa only [op_id] using h
  have hsum : (∑ i, sectionsMap f F (hBA i) (τ' i)) = σ := by
    apply Subtype.ext
    let incl := (sectionsSupportedIn F (baseChangeToSource f V) A.subset A.ambient
      A.subset_le_ambient A.isClosed_in_ambient).subtype
    change incl (∑ i, sectionsMap f F (hBA i) (τ' i)) = σ.val
    rw [map_sum]
    change (∑ i, (sectionsMap f F (hBA i) (τ' i)).val) = σ.val
    simpa only [hres] using hτsum
  refine ⟨τ', ?_⟩
  calc
    (∑ i, colimit.ι (diagram f F V) (B i) (τ' i)) =
        ∑ i, colimit.ι (diagram f F V) A (sectionsMap f F (hBA i) (τ' i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (ofTerm_enlargement f F V (hBA i) (τ' i)).symm
    _ = colimit.ι (diagram f F V) A (∑ i, sectionsMap f F (hBA i) (τ' i)) :=
      (map_sum (colimit.ι (diagram f F V) A).hom _ _).symm
    _ = colimit.ι (diagram f F V) A σ := congrArg (colimit.ι (diagram f F V) A) hsum

omit fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of maps out of the finite-support stalk can be checked on
supported-section representatives. This uses both colimit universal
properties and does not assume that a presheaf section has a single support. -/
theorem FiniteSupport.presheafFiber_hom_ext_supported
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {B : AddCommGrpCat.{u}}
    {a b : (toSmallEtalePoint ybar).presheafFiber.obj
      ((lowerShriekPresheaf f).obj F) ⟶ B}
    (h : ∀ (V : Y.Etale) (v : (toSmallEtalePoint ybar).fiber.obj V)
      (A : Admissible f V), colimit.ι (diagram f F V) A ≫
        (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F) ≫ a =
      colimit.ι (diagram f F V) A ≫
        (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F) ≫ b) :
    a = b := by
  apply (toSmallEtalePoint ybar).presheafFiber_hom_ext
  intro V v
  apply colimit.hom_ext
  intro A
  simpa only [Category.assoc] using h V v A

set_option backward.isDefEq.respectTransparency false in
private theorem pointed_open_restriction {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (O : V.left.Opens)
    (hv : v.left (default : Spec (.of ybar.K)) ∈ O) :
    ∃ (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W) (a : W ⟶ V),
      (toSmallEtalePoint ybar).fiber.map a w = v ∧ ∀ z : W.left, a.left z ∈ O := by
  let W : Y.Etale := Etale.mk (O.ι ≫ V.hom)
  let a : W ⟶ V := MorphismProperty.Over.homMk O.ι rfl
  let l : Spec (.of ybar.K) ⟶ O.toScheme := IsOpenImmersion.lift O.ι v.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : (z : Spec (.of ybar.K)) = default := Subsingleton.elim _ _
    rw [hz]
    exact hv)
  have hl : l ≫ O.ι = v.left := IsOpenImmersion.lift_fac _ _ _
  let w : (toSmallEtalePoint ybar).fiber.obj W := CategoryTheory.Over.homMk l (by
    change l ≫ (O.ι ≫ V.hom) = ybar.hom
    rw [← Category.assoc, hl]
    exact CategoryTheory.Over.w v)
  refine ⟨W, w, a, ?_, fun z ↦ z.property⟩
  apply CategoryTheory.Over.OverMorphism.ext
  exact hl

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSupport_fiber_point {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (z : LocallyClosedReduction.scheme A.subset)
    (hz : (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) z =
      v.left (default : Spec (.of ybar.K))) :
    ∃ x : Fiber f ybar, pairingPoint f ybar v x = LocallyClosedReduction.ι A.subset z ∧
      x ∈ supportOverFinset f ybar v A := by
  letI := A.toBase_isFinite
  letI : IsAlgClosed ybar.K := ybar.isAlgClosed
  obtain ⟨l, hl, hlt⟩ := finitePoint_fieldLift_exists
    (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) v.left z hz
  let x : Fiber f ybar := Fiber.of
    (l ≫ LocallyClosedReduction.ι A.subset ≫ pullback.snd V.hom f) (by
      have H := congrArg (fun k ↦ k ≫ V.hom) hl
      have hv : v.left ≫ V.hom = ybar.hom := CategoryTheory.Over.w v
      simpa only [Category.assoc, baseChangeToBase, pullback.condition] using H.trans hv)
  have hp : pairingSchemeHom f ybar v x = l ≫ LocallyClosedReduction.ι A.subset := by
    apply pullback.hom_ext
    · simpa only [pairingSchemeHom, pullback.lift_fst, baseChangeToBase, Category.assoc] using hl.symm
    · simp only [pairingSchemeHom, pullback.lift_snd, x, Fiber.of, Category.assoc]
  have ht : pairingPoint f ybar v x = LocallyClosedReduction.ι A.subset z := by
    change pairingSchemeHom f ybar v x (default : Spec (.of ybar.K)) = _
    rw [hp, Scheme.Hom.comp_apply, hlt]
  refine ⟨x, ht, (mem_supportOverFinset_iff f ybar v A x).mpr ?_⟩
  rw [ht, ← LocallyClosedReduction.range_ι A.subset]
  exact ⟨z, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem range_into_open {T R : Scheme.{u}} (i : T ⟶ R)
    (O : R.Opens) (j : T ⟶ O.toScheme) (hj : j ≫ O.ι = i) :
    Set.range j = O.ι ⁻¹' Set.range i := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (congrArg (fun k : T ⟶ R ↦ k t) hj).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, O.ι.injective ?_⟩
    exact (congrArg (fun k : T ⟶ R ↦ k t) hj).trans ht

set_option backward.isDefEq.respectTransparency false in
private theorem finite_of_closed_in_finite_open {V : Y.Etale}
    (Z : TopologicalSpace.LocallyCloseds (baseChangeScheme f V))
    (B : (baseChangeScheme f V).Opens) [IsFinite (B.ι ≫ baseChangeToBase f V)]
    (hZ : (Z : Set (baseChangeScheme f V)) ⊆ B)
    (hc : IsClosed (B.ι ⁻¹' (Z : Set (baseChangeScheme f V)))) :
    IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V) := by
  let j := IsOpenImmersion.lift B.ι (LocallyClosedReduction.ι Z)
    (by rw [Scheme.Opens.range_ι, LocallyClosedReduction.range_ι]; exact hZ)
  have hj : j ≫ B.ι = LocallyClosedReduction.ι Z := IsOpenImmersion.lift_fac _ _ _
  haveI : IsImmersion (j ≫ B.ι) := by rw [hj]; infer_instance
  haveI : IsImmersion j := IsImmersion.of_comp j B.ι
  have hr : IsClosed (Set.range j) := by
    rw [range_into_open f (LocallyClosedReduction.ι Z) B j hj,
      LocallyClosedReduction.range_ι]
    exact hc
  letI : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j hr
  rw [← hj, Category.assoc]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem finite_subsupport_closed {V : Y.Etale} (A : Admissible f V)
    (Z : TopologicalSpace.LocallyCloseds (baseChangeScheme f V))
    [IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V)]
    (hZ : (Z : Set (baseChangeScheme f V)) ⊆ A.subset) :
    IsClosed (A.ambient.ι ⁻¹' (Z : Set (baseChangeScheme f V))) := by
  let iA := LocallyClosedReduction.ι A.subset
  let iZ := LocallyClosedReduction.ι Z
  let jA := IsOpenImmersion.lift A.ambient.ι iA
    (by rw [Scheme.Opens.range_ι, LocallyClosedReduction.range_ι]; exact A.subset_le_ambient)
  have hjA : jA ≫ A.ambient.ι = iA := IsOpenImmersion.lift_fac _ _ _
  haveI : IsImmersion (jA ≫ A.ambient.ι) := by rw [hjA]; infer_instance
  haveI : IsImmersion jA := IsImmersion.of_comp jA A.ambient.ι
  have hrA : IsClosed (Set.range jA) := by
    rw [range_into_open f iA A.ambient jA hjA, LocallyClosedReduction.range_ι]
    exact A.isClosed_in_ambient
  letI : IsClosedImmersion jA := IsClosedImmersion.of_isPreimmersion jA hrA
  let j := LocallyClosedReduction.lift A.subset iZ
    (by rw [LocallyClosedReduction.range_ι]; exact hZ)
  have hj : j ≫ iA = iZ := LocallyClosedReduction.lift_ι _ _ _
  letI := A.toBase_isFinite
  haveI : IsFinite (j ≫ (iA ≫ baseChangeToBase f V)) := by
    rw [← Category.assoc, hj]
    infer_instance
  letI : IsFinite j := IsFinite.of_comp j (iA ≫ baseChangeToBase f V)
  have hfac : (j ≫ jA) ≫ A.ambient.ι = iZ := by
    rw [Category.assoc, hjA, hj]
  have hr : Set.range (j ≫ jA) = A.ambient.ι ⁻¹' (Z : Set (baseChangeScheme f V)) := by
    rw [range_into_open f iZ A.ambient (j ≫ jA) hfac, LocallyClosedReduction.range_ι]
  rw [← hr]
  exact (j ≫ jA).isClosedMap.isClosed_range

set_option backward.isDefEq.respectTransparency false in
/-- The inverse finite opens of finitely many supported geometric lifts admit
one pointed base on which all lie in the original ambient open. -/
private theorem inverseCharts_commonRestriction {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (n : ℕ) (x : Fin n → Fiber f ybar)
    (hm : ∀ i, x i ∈ supportOverFinset f ybar v A) :
    let U := ambientEtale f A
    let u := fun i ↦ ambientFiberLift f ybar v A (x i)
      (supportOverFinset_mem_ambient f ybar v A (hm i))
    ∃ (W : Y.Etale) (w : (toSmallEtalePoint ybar).fiber.obj W) (a : W ⟶ V)
      (b : ∀ i, W ⟶ inverseBaseEtale f ybar (x i) U (u i)),
      (toSmallEtalePoint ybar).fiber.map a w = v ∧
      (∀ i, (toSmallEtalePoint ybar).fiber.map (b i) w = inverseBaseLift f ybar (x i) U (u i)) ∧
      ∀ i, baseChangeSchemeMap f (b i) ⁻¹ᵁ inverseAmbientOpen f ybar (x i) U (u i) ≤
        baseChangeSchemeMap f a ⁻¹ᵁ A.ambient := by
  classical
  let U := ambientEtale f A
  let u := fun i ↦ ambientFiberLift f ybar v A (x i)
    (supportOverFinset_mem_ambient f ybar v A (hm i))
  let objs := fun i : Option (Fin n) ↦ i.elim
    (Functor.elementsMk (toSmallEtalePoint ybar).fiber V v)
    (fun j ↦ Functor.elementsMk (toSmallEtalePoint ybar).fiber
      (inverseBaseEtale f ybar (x j) U (u j)) (inverseBaseLift f ybar (x j) U (u j)))
  obtain ⟨Q⟩ := IsCofiltered.cone_nonempty (Discrete.functor objs)
  let W₀ := Q.pt.1
  let w₀ := Q.pt.2
  let a₀ : W₀ ⟶ V := (Q.π.app ⟨none⟩).1
  let b₀ : ∀ i, W₀ ⟶ inverseBaseEtale f ybar (x i) U (u i) :=
    fun i ↦ (Q.π.app ⟨some i⟩).1
  have ha₀ : (toSmallEtalePoint ybar).fiber.map a₀ w₀ = v := (Q.π.app ⟨none⟩).2
  have hb₀ (i) : (toSmallEtalePoint ybar).fiber.map (b₀ i) w₀ =
      inverseBaseLift f ybar (x i) U (u i) := (Q.π.app ⟨some i⟩).2
  let B := fun i ↦ baseChangeSchemeMap f (b₀ i) ⁻¹ᵁ inverseAmbientOpen f ybar (x i) U (u i)
  let A₀ := Admissible.pullback f a₀ A
  have hB (i) (z : Fiber f ybar) : pairingPoint f ybar w₀ z ∈ B i ↔ z = x i :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar (x i) U (u i) w₀ (b₀ i) (hb₀ i) z
  have hA (i) : pairingPoint f ybar w₀ (x i) ∈ A₀.ambient := by
    change baseChangeSchemeMap f a₀ (pairingPoint f ybar w₀ (x i)) ∈ A.ambient
    rw [pairingPoint_baseChange, ha₀]
    exact supportOverFinset_mem_ambient f ybar v A (hm i)
  have hn (i : Fin n) : ∃ N : W₀.left.Opens,
      w₀.left (default : Spec (.of ybar.K)) ∈ N ∧
      ∀ z : B i, ((B i).ι ≫ baseChangeToBase f W₀) z ∈ N → z.val ∈ A₀.ambient := by
    letI : IsFinite ((B i).ι ≫ baseChangeToBase f W₀) :=
      finiteOpen_baseChange_isFinite f (b₀ i) (inverseAmbientOpen f ybar (x i) U (u i))
        (inverseAmbient_isFinite f ybar (x i) U (u i))
    obtain ⟨N, hw, hN⟩ := exists_open_preimage_le_of_fiber_subset
      ((B i).ι ≫ baseChangeToBase f W₀) ((B i).ι ≫ baseChangeToBase f W₀).isClosedMap
      (w₀.left (default : Spec (.of ybar.K))) ((B i).ι ⁻¹ᵁ A₀.ambient) (by
        intro z hz
        change z.val ∈ A₀.ambient
        rw [finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w₀ (B i) (x i) (hB i)
          z.val z.property hz]
        exact hA i)
    exact ⟨N, hw, fun z hz ↦ hN hz⟩
  choose N hNpoint hN using hn
  let O : W₀.left.Opens := ⨅ i, N i
  have hwO : w₀.left (default : Spec (.of ybar.K)) ∈ O := by
    change w₀.left (default : Spec (.of ybar.K)) ∈ ((⨅ i, N i : W₀.left.Opens) : Set W₀.left)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hNpoint
  obtain ⟨W, w, c, hc, hcrange⟩ := pointed_open_restriction f ybar w₀ O hwO
  refine ⟨W, w, c ≫ a₀, fun i ↦ c ≫ b₀ i, ?_, ?_, ?_⟩
  · simpa only [Functor.map_comp, types_comp_apply, hc] using ha₀
  · intro i
    simpa only [Functor.map_comp, types_comp_apply, hc] using hb₀ i
  · intro i z hz
    have hzB : baseChangeSchemeMap f c z ∈ B i := by
      change baseChangeSchemeMap f (b₀ i) (baseChangeSchemeMap f c z) ∈
        inverseAmbientOpen f ybar (x i) U (u i)
      change baseChangeSchemeMap f (c ≫ b₀ i) z ∈
        inverseAmbientOpen f ybar (x i) U (u i) at hz
      rw [← Scheme.Hom.comp_apply, ← baseChangeSchemeMap_comp]
      exact hz
    have hp : baseChangeToBase f W₀ (baseChangeSchemeMap f c z) ∈ N i := by
      have H : baseChangeSchemeMap f c ≫ baseChangeToBase f W₀ =
          baseChangeToBase f W ≫ c.left := pullback.lift_fst _ _ _
      change (baseChangeSchemeMap f c ≫ baseChangeToBase f W₀) z ∈ N i
      rw [H, Scheme.Hom.comp_apply]
      exact (iInf_le N i) (hcrange (baseChangeToBase f W z))
    have hzA := hN i ⟨baseChangeSchemeMap f c z, hzB⟩ hp
    change baseChangeSchemeMap f (c ≫ a₀) z ∈ A.ambient
    rw [baseChangeSchemeMap_comp, Scheme.Hom.comp_apply]
    exact hzA

set_option backward.isDefEq.respectTransparency false in
/-- Finite singleton opens split a finite support into disjoint closed
subsupports after a pointed open shrinking of the base. Only the support
morphism, rather than the ambient morphism, is used as a closed map. -/
private theorem finite_open_support_partition {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    (n : ℕ) (x : Fin n → Fiber f ybar) (hxinj : Function.Injective x)
    (B : Fin n → (baseChangeScheme f V).Opens)
    (hfin : ∀ i, IsFinite ((B i).ι ≫ baseChangeToBase f V))
    (hBA : ∀ i, B i ≤ A.ambient)
    (hBx : ∀ i z, pairingPoint f ybar v z ∈ B i ↔ z = x i)
    (hex : ∀ z ∈ supportOverFinset f ybar v A, ∃ i, z = x i) :
    ∃ (N : V.left.Opens) (Z : Fin n → TopologicalSpace.LocallyCloseds (baseChangeScheme f V))
      (_ : ∀ i, IsFinite (LocallyClosedReduction.ι (Z i) ≫ baseChangeToBase f V)),
      v.left (default : Spec (.of ybar.K)) ∈ N ∧
      (∀ i, IsClosed (A.ambient.ι ⁻¹' (Z i : Set (baseChangeScheme f V)))) ∧
      (∀ i, (Z i : Set (baseChangeScheme f V)) ⊆ A.subset) ∧
      (∀ i, (Z i : Set (baseChangeScheme f V)) ⊆ B i) ∧
      Pairwise (fun i j ↦ Disjoint (Z i : Set (baseChangeScheme f V)) (Z j : Set _)) ∧
      ∀ z : baseChangeScheme f V, z ∈ (A.subset : Set _) →
        baseChangeToBase f V z ∈ N → z ∈ ⋃ i, (Z i : Set _) := by
  classical
  let P := baseChangeScheme f V
  have hclosedB (i : Fin n) : IsClosed ((B i).ι ⁻¹' (A.subset : Set P)) := by
    let k := P.homOfLE (hBA i)
    have he : k ⁻¹' (A.ambient.ι ⁻¹' (A.subset : Set P)) =
        (B i).ι ⁻¹' (A.subset : Set P) := by
      ext z
      change A.ambient.ι (k z) ∈ (A.subset : Set P) ↔ (B i).ι z ∈ (A.subset : Set P)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rw [← he]
    exact A.isClosed_in_ambient.preimage k.continuous
  let Z₀ : Fin n → TopologicalSpace.LocallyCloseds P := fun i ↦
    ⟨(A.subset : Set P) ∩ (B i : Set P), A.subset.property.inter (B i).isOpen.isLocallyClosed⟩
  have hf₀ (i : Fin n) : IsFinite (LocallyClosedReduction.ι (Z₀ i) ≫ baseChangeToBase f V) := by
    letI := hfin i
    apply finite_of_closed_in_finite_open f (Z₀ i) (B i) (fun _ hz ↦ hz.2)
    have he : (B i).ι ⁻¹' (Z₀ i : Set P) = (B i).ι ⁻¹' (A.subset : Set P) := by
      ext z
      exact ⟨And.left, fun hz ↦ ⟨hz, z.property⟩⟩
    rw [he]
    exact hclosedB i
  have hc₀ (i : Fin n) : IsClosed (A.ambient.ι ⁻¹' (Z₀ i : Set P)) := by
    letI := hf₀ i
    exact finite_subsupport_closed f A (Z₀ i) (fun _ hz ↦ hz.1)
  let other : Fin n → P.Opens := fun i ↦ ⨆ j : {j : Fin n // j ≠ i}, B j.val
  let Z : Fin n → TopologicalSpace.LocallyCloseds P := fun i ↦
    ⟨((A.subset : Set P) ∩ (B i : Set P)) ∩ (other i : Set P)ᶜ,
      (A.subset.property.inter (B i).isOpen.isLocallyClosed).inter
        (other i).isOpen.isClosed_compl.isLocallyClosed⟩
  have hf (i : Fin n) : IsFinite (LocallyClosedReduction.ι (Z i) ≫ baseChangeToBase f V) := by
    letI := hfin i
    apply finite_of_closed_in_finite_open f (Z i) (B i) (fun _ hz ↦ hz.1.2)
    have he : (B i).ι ⁻¹' (Z i : Set P) =
        ((B i).ι ⁻¹' (A.subset : Set P)) ∩ ((B i).ι ⁻¹' (other i : Set P)ᶜ) := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, z.property⟩, hz.2⟩⟩
    rw [he]
    exact (hclosedB i).inter ((other i).isOpen.isClosed_compl.preimage (B i).ι.continuous)
  have hc (i : Fin n) : IsClosed (A.ambient.ι ⁻¹' (Z i : Set P)) := by
    letI := hf i
    exact finite_subsupport_closed f A (Z i) (fun _ hz ↦ hz.1.1)
  have hd : Pairwise (fun i j ↦ Disjoint (Z i : Set P) (Z j : Set P)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hi.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j, hij.symm⟩, hj.1.2⟩)
  let iA := LocallyClosedReduction.ι A.subset
  let jA := IsOpenImmersion.lift A.ambient.ι iA
    (by rw [Scheme.Opens.range_ι, LocallyClosedReduction.range_ι]; exact A.subset_le_ambient)
  have hjA : jA ≫ A.ambient.ι = iA := IsOpenImmersion.lift_fac _ _ _
  have hcpre (i : Fin n) : IsClosed (iA ⁻¹' (B i : Set P)) := by
    have h := (hc₀ i).preimage jA.continuous
    have he : jA ⁻¹' (A.ambient.ι ⁻¹' (Z₀ i : Set P)) = iA ⁻¹' (B i : Set P) := by
      ext z
      change (A.ambient.ι (jA z) ∈ (A.subset : Set P) ∧ A.ambient.ι (jA z) ∈ (B i : Set P)) ↔ _
      rw [← Scheme.Hom.comp_apply, hjA]
      exact ⟨And.right, fun hz ↦ ⟨by
        rw [← LocallyClosedReduction.range_ι A.subset]
        exact ⟨z, rfl⟩, hz⟩⟩
    rw [← he]
    exact h
  have hcother (i : Fin n) : IsClosed (iA ⁻¹' (other i : Set P)) := by
    simpa only [other, TopologicalSpace.Opens.coe_iSup, Set.preimage_iUnion] using
      (isClosed_iUnion_of_finite (fun j : {j : Fin n // j ≠ i} ↦ hcpre j.val))
  let O : Fin n → (LocallyClosedReduction.scheme A.subset).Opens := fun i ↦
    (iA ⁻¹ᵁ B i) ⊓ ⟨(iA ⁻¹' (other i : Set P))ᶜ, (hcother i).isOpen_compl⟩
  let pA := iA ≫ baseChangeToBase f V
  letI := A.toBase_isFinite
  obtain ⟨N, hvN, hN⟩ := exists_open_preimage_le_of_fiber_subset pA pA.isClosedMap
    (v.left (default : Spec (.of ybar.K))) (⨆ i, O i) (by
      intro z hz
      obtain ⟨t, ht, hmem⟩ := finiteSupport_fiber_point f ybar v A z hz
      obtain ⟨i, rfl⟩ := hex t hmem
      apply TopologicalSpace.Opens.mem_iSup.mpr
      refine ⟨i, ?_⟩
      change iA z ∈ B i ∧ iA z ∉ other i
      constructor
      · rw [← ht]
        exact (hBx i (x i)).mpr rfl
      · intro ho
        obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp ho
        have he : x i = x j.val := (hBx j.val (x i)).mp (by rw [ht]; exact hj)
        exact j.property (hxinj he).symm)
  refine ⟨N, Z, hf, hvN, hc, (fun i z hz ↦ hz.1.1), (fun i z hz ↦ hz.1.2), hd, ?_⟩
  intro z hz hp
  rw [← LocallyClosedReduction.range_ι A.subset] at hz
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hN hp)
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change ((iA t ∈ (A.subset : Set P)) ∧ iA t ∈ B i) ∧ iA t ∉ other i
  refine ⟨⟨?_, hi.1⟩, hi.2⟩
  rw [← LocallyClosedReduction.range_ι A.subset]
  exact ⟨t, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equality on a finite singleton ambient can be checked at its marked germ. -/
private theorem finiteSingleton_germ_ext
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    [IsFinite (A.ambient.ι ≫ baseChangeToBase f V)] (x : Fiber f ybar)
    (hx : ∀ z : Fiber f ybar, pairingPoint f ybar v z ∈ A.ambient ↔ z = x)
    (σ τ : sections f F A)
    (h : supportGerm f ybar F v A x ((hx x).mpr rfl) σ =
      supportGerm f ybar F v A x ((hx x).mpr rfl) τ) :
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      (colimit.ι (diagram f F V) A σ) =
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      (colimit.ι (diagram f F V) A τ) := by
  let u := ambientFiberLift f ybar v A x ((hx x).mpr rfl)
  have hl : u.left ≫ A.ambient.ι = pairingSchemeHom f ybar v x :=
    IsOpenImmersion.lift_fac _ _ _
  have hp : u.left ≫ (A.ambient.ι ≫ baseChangeToBase f V) = v.left := by
    rw [← Category.assoc, hl]
    exact pullback.lift_fst _ _ _
  have hfiber (z : A.ambient)
      (hz : (A.ambient.ι ≫ baseChangeToBase f V) z =
        (A.ambient.ι ≫ baseChangeToBase f V) (u.left (default : Spec (.of ybar.K)))) :
      z = u.left (default : Spec (.of ybar.K)) := by
    apply Subtype.ext
    have hp' := congrArg (fun k : Spec (.of ybar.K) ⟶ V.left ↦ k default) hp
    have he := finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar v A.ambient x hx
      z.val z.property (hz.trans hp')
    exact he.trans (congrArg (fun k : Spec (.of ybar.K) ⟶ baseChangeScheme f V ↦ k default)
      hl).symm
  exact supported_germs_eq_of_finite_singleton f ybar F v A x u hp hfiber σ τ h

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary full finite singleton chart represents the canonical inverse
of its marked germ. The proof compares the actual chosen inverse chart on a
common pointed restriction and uses zero-germ local vanishing there. -/
private theorem finiteSingleton_reconstruction
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    [IsFinite (A.ambient.ι ≫ baseChangeToBase f V)]
    (hfull : ∀ z : baseChangeScheme f V, z ∈ (A.subset : Set _) ↔ z ∈ A.ambient)
    (x : Fiber f ybar)
    (hx : ∀ z : Fiber f ybar, pairingPoint f ybar v z ∈ A.ambient ↔ z = x)
    (σ : sections f F A) :
    (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F V) A σ) =
      stalkToLowerShriekPresheafFiber f ybar F x
        (supportGerm f ybar F v A x ((hx x).mpr rfl) σ) := by
  let U := ambientEtale f A
  let u := ambientFiberLift f ybar v A x ((hx x).mpr rfl)
  let t := inverseSupportTerm f ybar F x U u σ.val
  let T := Admissible.ofTerm f t
  obtain ⟨Q, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk (toSmallEtalePoint ybar).fiber V v)
    (Functor.elementsMk (toSmallEtalePoint ybar).fiber
      (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u))
  let W := Q.1
  let w := Q.2
  let ca := a.1
  let cb := b.1
  have ha : (toSmallEtalePoint ybar).fiber.map ca w = v := a.2
  have hb : (toSmallEtalePoint ybar).fiber.map cb w = inverseBaseLift f ybar x U u := b.2
  let B := baseChangeSchemeMap f ca ⁻¹ᵁ A.ambient
  let C := baseChangeSchemeMap f cb ⁻¹ᵁ inverseAmbientOpen f ybar x U u
  have hBx (z : Fiber f ybar) : pairingPoint f ybar w z ∈ B ↔ z = x := by
    change baseChangeSchemeMap f ca (pairingPoint f ybar w z) ∈ A.ambient ↔ _
    rw [pairingPoint_baseChange, ha]
    exact hx z
  have hCx (z : Fiber f ybar) : pairingPoint f ybar w z ∈ C ↔ z = x :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar x U u w cb hb z
  letI : IsFinite (B.ι ≫ baseChangeToBase f W) := finiteOpen_baseChange_isFinite f ca A.ambient
    inferInstance
  letI : IsFinite (C.ι ≫ baseChangeToBase f W) := finiteOpen_baseChange_isFinite f cb
    (inverseAmbientOpen f ybar x U u) (inverseAmbient_isFinite f ybar x U u)
  have hfiber (z : baseChangeScheme f W)
      (hz : baseChangeToBase f W z = w.left (default : Spec (.of ybar.K))) :
      z ∈ B ↔ z ∈ C := by
    constructor
    · intro hB
      rw [finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w B x hBx z hB hz]
      exact (hCx x).mpr rfl
    · intro hC
      rw [finiteAmbient_uniqueFiber_of_pairing_mem_iff f ybar w C x hCx z hC hz]
      exact (hBx x).mpr rfl
  obtain ⟨W', w', c, hc, hBC, _⟩ :=
    finiteOpens_commonPointedRestriction f ybar w B C hfiber
  let da := c ≫ ca
  let db := c ≫ cb
  have hda : (toSmallEtalePoint ybar).fiber.map da w' = v := by
    simpa only [da, Functor.map_comp, types_comp_apply, hc] using ha
  have hdb : (toSmallEtalePoint ybar).fiber.map db w' = inverseBaseLift f ybar x U u := by
    simpa only [db, Functor.map_comp, types_comp_apply, hc] using hb
  let A' := Admissible.pullback f da A
  let T' := Admissible.pullback f db T
  have hA : A'.ambient = baseChangeSchemeMap f c ⁻¹ᵁ B := by
    ext z
    change baseChangeSchemeMap f da z ∈ A.ambient ↔ _
    simp only [da, B, baseChangeSchemeMap_comp, Scheme.Hom.comp_apply]
    rfl
  have hT : T'.ambient = baseChangeSchemeMap f c ⁻¹ᵁ C := by
    ext z
    change baseChangeSchemeMap f db z ∈ inverseAmbientOpen f ybar x U u ↔ _
    simp only [db, C, baseChangeSchemeMap_comp, Scheme.Hom.comp_apply]
    rfl
  have he : A'.ambient = T'.ambient := hA.trans (hBC.trans hT.symm)
  have hfullA (z : baseChangeScheme f W') : z ∈ (A'.subset : Set _) ↔ z ∈ A'.ambient :=
    hfull (baseChangeSchemeMap f da z)
  have hfullT (z : baseChangeScheme f W') : z ∈ (T'.subset : Set _) ↔ z ∈ T'.ambient := by
    change baseChangeSchemeMap f db z ∈ Set.range (inverseAmbientOpen f ybar x U u).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hAT : A' ≤ T' := ⟨fun z hz ↦ (hfullT z).mpr (he ▸ (hfullA z).mp hz), he.symm.le⟩
  let σA : sections f F A' := (restriction f F da).app A σ
  let σT : sections f F T' := (restriction f F db).app T ⟨t.sec, t.mem_sectionsSupportedIn⟩
  have hxT : pairingPoint f ybar w' x ∈ T'.ambient :=
    (inverseAmbientOpen_pullback_pairing_mem_iff f ybar x U u w' db hdb x).mpr rfl
  have hxA : pairingPoint f ybar w' x ∈ A'.ambient := he.symm ▸ hxT
  have hgA : supportGerm f ybar F w' T' x hxT (sectionsMap f F hAT σA) =
      supportGerm f ybar F v A x ((hx x).mpr rfl) σ := by
    rw [supportGerm_sectionsMap]
    have hx₀ : pairingPoint f ybar ((toSmallEtalePoint ybar).fiber.map da w') x ∈
        (A.ambient : Set (baseChangeScheme f V)) := by
      rw [hda]
      exact (hx x).mpr rfl
    have h := supportGerm_baseChange f ybar F da w' A x hxA hx₀ σ
    simpa only [hda] using h
  have hgT : supportGerm f ybar F w' T' x hxT σT =
      supportGerm f ybar F v A x ((hx x).mpr rfl) σ :=
    inverseSupportTerm_restriction_supportGerm f ybar F x U u σ.val w' db hdb hxT
  letI : IsFinite (T'.ambient.ι ≫ baseChangeToBase f W') :=
    finiteOpen_baseChange_isFinite f db (inverseAmbientOpen f ybar x U u)
      (inverseAmbient_isFinite f ybar x U u)
  have hTx (z : Fiber f ybar) : pairingPoint f ybar w' z ∈ T'.ambient ↔ z = x :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar x U u w' db hdb z
  have hclasses := finiteSingleton_germ_ext f ybar F w' T' x hTx
    (sectionsMap f F hAT σA) σT (hgA.trans hgT.symm)
  have hleft := (toSmallEtalePoint ybar).toPresheafFiber_w_apply da w'
    ((lowerShriekPresheaf f).obj F) (colimit.ι (diagram f F V) A σ)
  have hright := (toSmallEtalePoint ybar).toPresheafFiber_w_apply db w'
    ((lowerShriekPresheaf f).obj F) (ofTerm f F _ t)
  have hrestrictA := ConcreteCategory.congr_hom (restriction_colimit_ι f F da A) σ
  have hrestrictT := inverseSupportTerm_restriction f ybar F x U u σ.val db
  change ((lowerShriekPresheaf f).obj F).map da.op (colimit.ι (diagram f F V) A σ) =
    colimit.ι (diagram f F W') A' σA at hrestrictA
  rw [hda, hrestrictA] at hleft
  rw [hdb, hrestrictT] at hright
  have henlarge := ofTerm_enlargement f F W' hAT σA
  rw [henlarge] at hclasses
  have h := hleft.symm.trans (hclasses.trans hright)
  change _ = stalkToLowerShriekPresheafFiber f ybar F x
    ((toSmallEtalePoint x.point).toPresheafFiber U u F.1 σ.val)
  exact h.trans (stalkToLowerShriekPresheafFiber_germ f ybar F x U u σ.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison followed by the inverse is the identity on every full
finite singleton support representative. -/
private theorem comparison_retraction_finiteSingleton
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V)
    [IsFinite (A.ambient.ι ≫ baseChangeToBase f V)]
    (hfull : ∀ z : baseChangeScheme f V, z ∈ (A.subset : Set _) ↔ z ∈ A.ambient)
    (x : Fiber f ybar)
    (hx : ∀ z : Fiber f ybar, pairingPoint f ybar v z ∈ A.ambient ↔ z = x)
    (σ : sections f F A) :
    (lowerShriekPresheafStalkComparisonInv f ybar).app F
      ((lowerShriekPresheafStalkComparison f ybar).app F
        ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
          (colimit.ι (diagram f F V) A σ))) =
      (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F V) A σ) := by
  have hs : supportOverFinset f ybar v A = {x} := by
    ext z
    rw [mem_supportOverFinset_iff, Finset.mem_singleton, hfull]
    exact hx z
  have hc := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc
      (fun V v ↦ lowerShriekPresheafToCoproduct f ybar F v)
      (fun _ _ g v ↦ lowerShriekPresheafToCoproduct_naturality f ybar F g v) V v)
    (colimit.ι (diagram f F V) A σ)
  change (lowerShriekPresheafStalkComparison f ybar).app F
      ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F V) A σ)) =
      lowerShriekPresheafToCoproduct f ybar F v (colimit.ι (diagram f F V) A σ) at hc
  have hcp := ConcreteCategory.congr_hom
    (lowerShriekPresheafToCoproduct_coprojection f ybar F v A) σ
  change lowerShriekPresheafToCoproduct f ybar F v (colimit.ι (diagram f F V) A σ) =
    supportToCoproduct f ybar F v A σ at hcp
  have hsumG : supportToCoproduct f ybar F v A σ =
      (Sigma.ι (fun z : Fiber f ybar ↦ (toSmallEtalePoint z.point).sheafFiber.obj F) x)
        (supportGerm f ybar F v A x ((hx x).mpr rfl) σ) := by
    rw [supportToCoproduct_apply_eq_sum, hs, Finset.sum_singleton,
      supportGermOrZero_apply_of_mem f ybar F v A x ((hx x).mpr rfl)]
  have hι := ConcreteCategory.congr_hom (lowerShriekPresheafStalkComparisonInv_ι f ybar F x)
    (supportGerm f ybar F v A x ((hx x).mpr rfl) σ)
  exact (congrArg ((lowerShriekPresheafStalkComparisonInv f ybar).app F)
    (hc.trans (hcp.trans hsumG))).trans
      (hι.trans (finiteSingleton_reconstruction f ybar F v A hfull x hx σ).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient open of a pulled-back inverse pair is its actual inverse image. -/
private theorem inverseSupport_pullback_ambient
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) {W : Y.Etale}
    (b : W ⟶ inverseBaseEtale f ybar x U u) :
    (Admissible.pullback f b (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))).ambient =
      baseChangeSchemeMap f b ⁻¹ᵁ inverseAmbientOpen f ybar x U u := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back an inverse representative preserves its full open support. -/
private theorem inverseSupport_pullback_full
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) {W : Y.Etale}
    (b : W ⟶ inverseBaseEtale f ybar x U u) (z : baseChangeScheme f W) :
    let C := Admissible.pullback f b (Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))
    z ∈ (C.subset : Set (baseChangeScheme f W)) ↔ z ∈ C.ambient := by
  change baseChangeSchemeMap f b z ∈ Set.range (inverseAmbientOpen f ybar x U u).ι ↔
    baseChangeSchemeMap f b z ∈ inverseAmbientOpen f ybar x U u
  exact Iff.of_eq (congrArg (fun T : Set (baseChangeScheme f (inverseBaseEtale f ybar x U u)) ↦
    baseChangeSchemeMap f b z ∈ T) (Scheme.Opens.range_ι (inverseAmbientOpen f ybar x U u)))

set_option backward.isDefEq.respectTransparency false in
/-- Support enlargement transfers the singleton-chart retraction calculation
to every supported section on the smaller support. -/
private theorem comparison_retraction_enlarged
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A B : Admissible f V)
    [IsFinite (B.ambient.ι ≫ baseChangeToBase f V)] (h : A ≤ B)
    (hfull : ∀ z : baseChangeScheme f V, z ∈ (B.subset : Set _) ↔ z ∈ B.ambient)
    (x : Fiber f ybar)
    (hx : ∀ z : Fiber f ybar, pairingPoint f ybar v z ∈ B.ambient ↔ z = x)
    (σ : sections f F A) :
    (lowerShriekPresheafStalkComparisonInv f ybar).app F
      ((lowerShriekPresheafStalkComparison f ybar).app F
        ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
          (colimit.ι (diagram f F V) A σ))) =
      (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F V) A σ) := by
  let r := (lowerShriekPresheafStalkComparison f ybar).app F ≫
    (lowerShriekPresheafStalkComparisonInv f ybar).app F
  have hg := congrArg
    ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F))
    (ofTerm_enlargement f F V h σ).symm
  have hfix := comparison_retraction_finiteSingleton f ybar F v B hfull x hx
    (sectionsMap f F h σ)
  exact (congrArg r hg).trans (hfix.trans hg.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Every supported representative is reconstructed from the finite singleton
opens attached to its geometric fibre. This is the representative-level left
inverse calculation, including the base changes and support enlargements. -/
private theorem comparison_retraction_representative
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : Admissible f V) (σ : sections f F A) :
    (lowerShriekPresheafStalkComparisonInv f ybar).app F
      ((lowerShriekPresheafStalkComparison f ybar).app F
        ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
          (colimit.ι (diagram f F V) A σ))) =
      (toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F V) A σ) := by
  classical
  let S := supportOverFinset f ybar v A
  let n := Fintype.card ↥S
  let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  let x : Fin n → Fiber f ybar := fun i ↦ (e i).val
  have hm (i : Fin n) : x i ∈ supportOverFinset f ybar v A := (e i).property
  have hxinj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  have hex (z : Fiber f ybar) (hz : z ∈ supportOverFinset f ybar v A) : ∃ i, z = x i := by
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    change z = (e (e.symm ⟨z, hz⟩)).val
    rw [Equiv.apply_symm_apply]
  let U := ambientEtale f A
  let u := fun i ↦ ambientFiberLift f ybar v A (x i)
    (supportOverFinset_mem_ambient f ybar v A (hm i))
  obtain ⟨W, w, a, b, ha, hb, hBA⟩ := inverseCharts_commonRestriction f ybar v A n x hm
  let A₀ := Admissible.pullback f a A
  let σ₀ : sections f F A₀ := (restriction f F a).app A σ
  let B := fun i ↦ baseChangeSchemeMap f (b i) ⁻¹ᵁ inverseAmbientOpen f ybar (x i) U (u i)
  have hfin (i : Fin n) : IsFinite ((B i).ι ≫ baseChangeToBase f W) :=
    finiteOpen_baseChange_isFinite f (b i) (inverseAmbientOpen f ybar (x i) U (u i))
      (inverseAmbient_isFinite f ybar (x i) U (u i))
  have hBx (i : Fin n) (z : Fiber f ybar) : pairingPoint f ybar w z ∈ B i ↔ z = x i :=
    inverseAmbientOpen_pullback_pairing_mem_iff f ybar (x i) U (u i) w (b i) (hb i) z
  have hs₀ : supportOverFinset f ybar w A₀ = supportOverFinset f ybar v A := by
    rw [supportOverFinset_pullback, ha]
  have hex₀ (z : Fiber f ybar) (hz : z ∈ supportOverFinset f ybar w A₀) : ∃ i, z = x i :=
    hex z (hs₀ ▸ hz)
  obtain ⟨N, Z, hfZ, hwN, hcZ, hsubZ, hsubB, hdZ, hcoverN⟩ :=
    finite_open_support_partition f ybar w A₀ n x hxinj B hfin hBA hBx hex₀
  letI : ∀ i, IsFinite (LocallyClosedReduction.ι (Z i) ≫ baseChangeToBase f W) := hfZ
  let D := fun i ↦ Admissible.of f (Z i) A₀.ambient
    ((hsubZ i).trans A₀.subset_le_ambient) (hcZ i)
  have hDA (i : Fin n) : D i ≤ A₀ := ⟨hsubZ i, le_refl _⟩
  obtain ⟨W', w', c, hc, hcrange⟩ := pointed_open_restriction f ybar w N hwN
  let A₁ := Admissible.pullback f c A₀
  let σ₁ : sections f F A₁ := (restriction f F c).app A₀ σ₀
  let D₁ := fun i ↦ Admissible.pullback f c (D i)
  have hsub₁ (i : Fin n) : ((D₁ i).subset : Set (baseChangeScheme f W')) ⊆ A₁.subset :=
    (Admissible.pullback_mono f c (hDA i)).1
  have hclosed₁ (i : Fin n) :
      IsClosed (A₁.ambient.ι ⁻¹' ((D₁ i).subset : Set (baseChangeScheme f W'))) :=
    (D₁ i).isClosed_in_ambient
  have hdisjoint₁ : Pairwise (fun i j ↦ Disjoint
      ((D₁ i).subset : Set (baseChangeScheme f W')) ((D₁ j).subset : Set _)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact Set.disjoint_left.mp (hdZ hij) hi hj
  have hcover₁ : (A₁.subset : Set (baseChangeScheme f W')) ⊆
      ⋃ i, ((D₁ i).subset : Set _) := by
    intro z hz
    have hp : baseChangeToBase f W (baseChangeSchemeMap f c z) ∈ N := by
      have H : baseChangeSchemeMap f c ≫ baseChangeToBase f W =
          baseChangeToBase f W' ≫ c.left := pullback.lift_fst _ _ _
      change (baseChangeSchemeMap f c ≫ baseChangeToBase f W) z ∈ N
      rw [H, Scheme.Hom.comp_apply]
      exact hcrange (baseChangeToBase f W' z)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcoverN (baseChangeSchemeMap f c z) hz hp)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  letI : ∀ i, IsFinite (LocallyClosedReduction.ι (D₁ i).subset ≫ baseChangeToBase f W') :=
    fun i ↦ (D₁ i).toBase_isFinite
  obtain ⟨τ, hsum⟩ := coprojection_eq_sum_of_disjoint_supports f F A₁ σ₁ n
    (fun i ↦ (D₁ i).subset) hsub₁ hclosed₁ hdisjoint₁ hcover₁
  change (∑ i, colimit.ι (diagram f F W') (D₁ i) (τ i)) =
    colimit.ι (diagram f F W') A₁ σ₁ at hsum
  let T := fun i ↦ Admissible.ofTerm f (inverseSupportTerm f ybar F (x i) U (u i) 0)
  let C₀ := fun i ↦ Admissible.pullback f (b i) (T i)
  let C₁ := fun i ↦ Admissible.pullback f c (C₀ i)
  have hC₀ambient (i : Fin n) : (C₀ i).ambient = B i :=
    inverseSupport_pullback_ambient f ybar F (x i) U (u i) 0 (b i)
  have hC₁ambient (i : Fin n) : (C₁ i).ambient = baseChangeSchemeMap f c ⁻¹ᵁ B i :=
    congrArg (fun O ↦ baseChangeSchemeMap f c ⁻¹ᵁ O) (hC₀ambient i)
  have hfull₀ (i : Fin n) (z : baseChangeScheme f W) :
      z ∈ ((C₀ i).subset : Set _) ↔ z ∈ (C₀ i).ambient :=
    inverseSupport_pullback_full f ybar F (x i) U (u i) 0 (b i) z
  have hfull₁ (i : Fin n) (z : baseChangeScheme f W') :
      z ∈ ((C₁ i).subset : Set _) ↔ z ∈ (C₁ i).ambient :=
    hfull₀ i (baseChangeSchemeMap f c z)
  have hCx (i : Fin n) (z : Fiber f ybar) :
      pairingPoint f ybar w' z ∈ (C₁ i).ambient ↔ z = x i := by
    rw [hC₁ambient i]
    change baseChangeSchemeMap f c (pairingPoint f ybar w' z) ∈ B i ↔ _
    rw [pairingPoint_baseChange, hc]
    exact hBx i z
  have hDC (i : Fin n) : D₁ i ≤ C₁ i := by
    apply (Admissible.le_iff f (D₁ i) (C₁ i)).mpr
    constructor
    · intro z hz
      apply (hfull₁ i z).mpr
      rw [hC₁ambient i]
      exact hsubB i (show baseChangeSchemeMap f c z ∈ (Z i : Set (baseChangeScheme f W)) from hz)
    · intro z hz
      change z ∈ (C₁ i).ambient at hz
      change z ∈ (D₁ i).ambient
      rw [hC₁ambient i] at hz
      exact hBA i hz
  let r := (lowerShriekPresheafStalkComparison f ybar).app F ≫
    (lowerShriekPresheafStalkComparisonInv f ybar).app F
  have hri (i : Fin n) : r
      ((toSmallEtalePoint ybar).toPresheafFiber W' w' ((lowerShriekPresheaf f).obj F)
        (colimit.ι (diagram f F W') (D₁ i) (τ i))) =
    (toSmallEtalePoint ybar).toPresheafFiber W' w' ((lowerShriekPresheaf f).obj F)
      (colimit.ι (diagram f F W') (D₁ i) (τ i)) := by
    letI : IsFinite ((C₁ i).ambient.ι ≫ baseChangeToBase f W') := by
      rw [hC₁ambient i]
      exact finiteOpen_baseChange_isFinite f c (B i) (hfin i)
    exact comparison_retraction_enlarged f ybar F w' (D₁ i) (C₁ i) (hDC i)
      (hfull₁ i) (x i) (hCx i) (τ i)
  have hrestrictA := ConcreteCategory.congr_hom (restriction_colimit_ι f F a A) σ
  change ((lowerShriekPresheaf f).obj F).map a.op (colimit.ι (diagram f F V) A σ) =
    colimit.ι (diagram f F W) A₀ σ₀ at hrestrictA
  have hrestrictC := ConcreteCategory.congr_hom (restriction_colimit_ι f F c A₀) σ₀
  change ((lowerShriekPresheaf f).obj F).map c.op (colimit.ι (diagram f F W) A₀ σ₀) =
    colimit.ι (diagram f F W') A₁ σ₁ at hrestrictC
  have hga := (toSmallEtalePoint ybar).toPresheafFiber_w_apply a w
    ((lowerShriekPresheaf f).obj F) (colimit.ι (diagram f F V) A σ)
  rw [ha, hrestrictA] at hga
  have hgc := (toSmallEtalePoint ybar).toPresheafFiber_w_apply c w'
    ((lowerShriekPresheaf f).obj F) (colimit.ι (diagram f F W) A₀ σ₀)
  rw [hc, hrestrictC] at hgc
  have hg := hga.symm.trans hgc.symm
  let g := (toSmallEtalePoint ybar).toPresheafFiber W' w' ((lowerShriekPresheaf f).obj F)
  have hsG : g (colimit.ι (diagram f F W') A₁ σ₁) =
      ∑ i, g (colimit.ι (diagram f F W') (D₁ i) (τ i)) :=
    (congrArg g hsum).symm.trans (map_sum g.hom
      (fun i : Fin n ↦ colimit.ι (diagram f F W') (D₁ i) (τ i)) Finset.univ)
  have hsR : r (∑ i, g (colimit.ι (diagram f F W') (D₁ i) (τ i))) =
      ∑ i, g (colimit.ι (diagram f F W') (D₁ i) (τ i)) :=
    (map_sum r.hom
      (fun i : Fin n ↦ g (colimit.ι (diagram f F W') (D₁ i) (τ i))) Finset.univ).trans
      (Finset.sum_congr rfl (fun i hi ↦ hri i))
  change r _ = _
  exact (congrArg r (hg.trans hsG)).trans (hsR.trans (hg.trans hsG).symm)

/-- The finite-support stalk comparison followed by its inverse is the
identity. -/
theorem lowerShriekPresheafStalkComparison_hom_inv_id :
    lowerShriekPresheafStalkComparison f ybar ≫
        lowerShriekPresheafStalkComparisonInv f ybar = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  simp only [NatTrans.comp_app, NatTrans.id_app]
  apply presheafFiber_hom_ext_supported f ybar F
  intro V v A
  apply ConcreteCategory.hom_ext
  intro σ
  exact comparison_retraction_representative f ybar F v A σ

end AlgebraicGeometry.Scheme.Etale

end
