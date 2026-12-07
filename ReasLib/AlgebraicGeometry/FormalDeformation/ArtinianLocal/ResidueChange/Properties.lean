module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange.Cofibered
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange.Residue
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Transfer of predeformation and Schlessinger conditions along residue-field change

Predeformation, (S1), (S2), and (RS) pass from a cofibered groupoid over
`C_{Λ, k}` to its reindexing `residueChangeOver p` over `C_{Λ, l}`.
-/

@[expose] public section

open CategoryTheory Functor

universe u v w

namespace ArtinianLocalAlgCat

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]

namespace residueChangeOver

/-- Residue-field change sends surjective algebra maps to surjective algebra maps. -/
theorem map_surjective {B B' : ArtinianLocalAlgCat Λ l} (f : B ⟶ B')
    (hf : Function.Surjective f.hom) :
    Function.Surjective ((residueChangeFunctor Λ k l).map f).hom := by
  intro z
  obtain ⟨b, hb⟩ := hf z.val.1
  have matching : (b, z.val.2) ∈
      AlgHom.pullback (toResidue B).hom (IsScalarTower.toAlgHom Λ k l) := by
    have h := congrArg (fun h => h (IsLocalRing.residue B.carrier b)) f.residue_compat
    change (toResidue B').hom (f.hom b) = (toResidue B).hom b at h
    change (toResidue B).hom b = algebraMap k l z.val.2
    rw [← h, hb]
    exact z.property
  exact ⟨⟨(b, z.val.2), matching⟩, Subtype.ext (Prod.ext hb rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Residue-field change preserves pullback squares in `ArtinianLocalAlgCat`. -/
theorem map_isPullback {A A1 A2 P : ArtinianLocalAlgCat Λ l}
    {f1 : A1 ⟶ A} {f2 : A2 ⟶ A} {π1 : P ⟶ A1} {π2 : P ⟶ A2}
    (h : IsPullback π1 π2 f1 f2) :
    IsPullback ((residueChangeFunctor Λ k l).map π1)
      ((residueChangeFunctor Λ k l).map π2)
      ((residueChangeFunctor Λ k l).map f1)
      ((residueChangeFunctor Λ k l).map f2) := by
  let u := residueChangeFunctor Λ k l
  have hs : Function.Surjective (pullbackResidueFieldHom f1 f2) := by
    intro z
    obtain ⟨a, ha⟩ := toResidueHom_surjective P z
    let pair : AlgHom.pullback f1.hom f2.hom :=
      ⟨(π1.hom a, π2.hom a), congrArg (fun t : P ⟶ A => t.hom a) h.w⟩
    refine ⟨IsLocalRing.residue _ pair, ?_⟩
    exact (congrArg (fun t => t (IsLocalRing.residue P.carrier a)) π1.residue_compat).trans ha
  let Q := pullbackOfResidueSurjective f1 f2 hs
  let ρ1 : Q ⟶ A1 := Hom.of (AlgHom.pullbackFst f1.hom f2.hom)
    (instIsLocalHom_cospanPullbackFst f1 f2) rfl
  let ρ2 : Q ⟶ A2 := Hom.of (AlgHom.pullbackSnd f1.hom f2.hom)
    (instIsLocalHom_cospanPullbackSnd f1 f2) (pullbackResidueFieldHom_eq_snd f1 f2).symm
  have hQ : IsPullback ρ1 ρ2 f1 f2 := by
    have square : ρ1 ≫ f1 = ρ2 ≫ f2 := by
      apply Hom.ext
      exact AlgHom.ext fun z => z.property
    let lift (s : Limits.PullbackCone f1 f2) : s.pt ⟶ Q := by
      let a : s.pt.carrier →ₐ[Λ] Q.carrier :=
        AlgHom.codRestrict (s.fst.hom.prod s.snd.hom) _
          (fun z => congrArg (fun t : s.pt ⟶ A => t.hom z) s.condition)
      have localness : IsLocalHom a := by
        refine ⟨fun z hz => ?_⟩
        exact s.fst.isLocalHom.map_nonunit z
          (hz.map (AlgHom.pullbackFst f1.hom f2.hom))
      refine Hom.of a localness ?_
      apply AlgHom.ext
      intro z
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
      exact congrArg (fun t => t (IsLocalRing.residue s.pt.carrier z)) s.fst.residue_compat
    apply IsPullback.of_isLimit (c := Limits.PullbackCone.mk ρ1 ρ2 square)
    apply Limits.PullbackCone.IsLimit.mk square lift
    · intro s
      apply Hom.ext
      exact AlgHom.ext fun _ => rfl
    · intro s
      apply Hom.ext
      exact AlgHom.ext fun _ => rfl
    · intro s m hm1 hm2
      apply Hom.ext
      apply AlgHom.ext
      intro z
      apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.hom z) hm1)
        (congrArg (fun t => t.hom z) hm2)
  let e := h.isoIsPullback _ _ hQ
  have einj : Function.Injective e.hom.hom := by
    intro a b hab
    have ha := congrArg (fun t : P ⟶ P => t.hom a) e.hom_inv_id
    have hb := congrArg (fun t : P ⟶ P => t.hom b) e.hom_inv_id
    exact ha.symm.trans ((congrArg e.inv.hom hab).trans hb)
  have first (z : Q.carrier) : π1.hom (e.inv.hom z) = z.val.1 :=
    congrArg (fun t => t.hom z) (h.isoIsPullback_inv_fst _ _ hQ)
  have second (z : Q.carrier) : π2.hom (e.inv.hom z) = z.val.2 :=
    congrArg (fun t => t.hom z) (h.isoIsPullback_inv_snd _ _ hQ)
  have forwardFirst (z : P.carrier) : (e.hom.hom z).val.1 = π1.hom z :=
    congrArg (fun t => t.hom z) (h.isoIsPullback_hom_fst _ _ hQ)
  have forwardSecond (z : P.carrier) : (e.hom.hom z).val.2 = π2.hom z :=
    congrArg (fun t => t.hom z) (h.isoIsPullback_hom_snd _ _ hQ)
  have square := u.map_commSq h.toCommSq
  let lift (s : Limits.PullbackCone (u.map f1) (u.map f2)) : s.pt ⟶ u.obj P := by
    let a := (residueChangeFst k A1).comp s.fst.hom
    let b := (residueChangeFst k A2).comp s.snd.hom
    let pair : s.pt.carrier →ₐ[Λ] Q.carrier :=
      AlgHom.codRestrict (a.prod b) _ (fun z =>
        congrArg (fun t : s.pt ⟶ u.obj A => (t.hom z).val.1) s.condition)
    let pmap := e.inv.hom.comp pair
    let scalar := (residueChangeSnd k A1).hom.comp s.fst.hom
    let aP : s.pt.carrier →ₐ[Λ] (u.obj P).carrier :=
      AlgHom.codRestrict (pmap.prod scalar) _ (by
        intro z
        have hp := congrArg (fun t => t (IsLocalRing.residue P.carrier (pmap z)))
          π1.residue_compat
        change (toResidue A1).hom (π1.hom (pmap z)) = (toResidue P).hom (pmap z) at hp
        change (toResidue P).hom (pmap z) = algebraMap k l (scalar z)
        rw [← hp, show π1.hom (pmap z) = a z from first (pair z)]
        exact (s.fst.hom z).property)
    have fstEq (z : s.pt.carrier) : (u.map π1).hom (aP z) = s.fst.hom z := by
      apply Subtype.ext
      exact Prod.ext (first (pair z)) rfl
    have localness : IsLocalHom aP := by
      refine ⟨fun z hz => s.fst.isLocalHom.map_nonunit z ?_⟩
      rw [← fstEq z]
      exact hz.map (u.map π1).hom
    refine Hom.of aP localness ?_
    apply AlgHom.ext
    intro z
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
    exact congrArg (fun t => t (IsLocalRing.residue s.pt.carrier z)) s.fst.residue_compat
  have fstEq (s : Limits.PullbackCone (u.map f1) (u.map f2)) :
      lift s ≫ u.map π1 = s.fst := by
    apply Hom.ext
    apply AlgHom.ext
    intro z
    apply Subtype.ext
    exact Prod.ext (first _) rfl
  have sndEq (s : Limits.PullbackCone (u.map f1) (u.map f2)) :
      lift s ≫ u.map π2 = s.snd := by
    apply Hom.ext
    apply AlgHom.ext
    intro z
    apply Subtype.ext
    exact Prod.ext (second _) (congrArg (fun t : s.pt ⟶ u.obj A => (t.hom z).val.2) s.condition)
  apply IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ square.w)
  apply Limits.PullbackCone.IsLimit.mk square.w lift fstEq sndEq
  intro s m hm1 hm2
  apply Hom.ext
  apply AlgHom.ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · apply einj
    apply Subtype.ext
    apply Prod.ext
    · rw [forwardFirst, forwardFirst]
      exact (congrArg (fun t => (t.hom z).val.1) hm1).trans
        (congrArg (fun t => (t.hom z).val.1) (fstEq s)).symm
    · rw [forwardSecond, forwardSecond]
      exact (congrArg (fun t => (t.hom z).val.1) hm2).trans
        (congrArg (fun t => (t.hom z).val.1) (sndEq s)).symm
  · exact (congrArg (fun t => (t.hom z).val.2) hm1).trans
      (congrArg (fun t => (t.hom z).val.2) (fstEq s)).symm

variable {F : Type v} [Category.{w} F] (p : F ⥤ ArtinianLocalAlgCat Λ k)

set_option backward.isDefEq.respectTransparency false in
private theorem uniqueHomOverResidue [IsPredeformationCategory p]
    {X Y : F} (iX : p.obj X ≅ residue Λ k) (iY : p.obj Y ≅ residue Λ k) :
    ∃! φ : X ⟶ Y, p.IsHomLift (iX.hom ≫ iY.inv) φ := by
  let x := Chosen.pushforwardObj p iX.hom (Fiber.mk (rfl : p.obj X = p.obj X))
  let y := Chosen.pushforwardObj p iY.hom (Fiber.mk (rfl : p.obj Y = p.obj Y))
  let α := Chosen.pushforwardHom p iX.hom (Fiber.mk (rfl : p.obj X = p.obj X))
  let β := Chosen.pushforwardHom p iY.hom (Fiber.mk (rfl : p.obj Y = p.obj Y))
  letI : p.IsStronglyCocartesian iX.hom α := Chosen.pushforwardHom.isStronglyCocartesian _ _ _
  letI : p.IsStronglyCocartesian iY.hom β := Chosen.pushforwardHom.isStronglyCocartesian _ _ _
  letI : IsIso α := IsStronglyCocartesian.isIso_of_base_isIso p iX.hom α
  letI : IsIso β := IsStronglyCocartesian.isIso_of_base_isIso p iY.hom β
  letI : p.IsHomLift iX.hom α :=
    (inferInstance : p.IsStronglyCocartesian iX.hom α).toIsHomLift
  letI : p.IsHomLift iY.hom β :=
    (inferInstance : p.IsStronglyCocartesian iY.hom β).toIsHomLift
  obtain ⟨⟨γ⟩, huniq⟩ := IsPredeformationCategory.unique_residueHom (p := p) x y
  letI := γ.property
  letI : p.IsHomLift iX.hom (asIso α).hom := by
    change p.IsHomLift iX.hom α
    infer_instance
  letI : p.IsHomLift iY.hom (asIso β).hom := by
    change p.IsHomLift iY.hom β
    infer_instance
  letI : p.IsHomLift iX.inv (inv α) := IsHomLift.inv_lift_inv p iX (asIso α)
  letI : p.IsHomLift iY.inv (inv β) := IsHomLift.inv_lift_inv p iY (asIso β)
  let φ := α ≫ γ.val ≫ inv β
  have hφ : p.IsHomLift (iX.hom ≫ iY.inv) φ := by
    have := IsHomLift.comp p (𝟙 (residue Λ k)) iY.inv γ.val (inv β)
    simpa only [Category.id_comp] using IsHomLift.comp p iX.hom
      (𝟙 (residue Λ k) ≫ iY.inv) α (γ.val ≫ inv β)
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  letI := hψ
  have hψ' : p.IsHomLift (𝟙 (residue Λ k)) (inv α ≫ ψ ≫ β) := by
    have := IsHomLift.comp p (iX.hom ≫ iY.inv) iY.hom ψ β
    have := IsHomLift.comp p iX.inv ((iX.hom ≫ iY.inv) ≫ iY.hom)
      (inv α) (ψ ≫ β)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using this
  have heq : (⟨inv α ≫ ψ ≫ β, hψ'⟩ : x ⟶ y) = γ := huniq.elim _ _
  have heq' := congrArg Subtype.val heq
  have h := congrArg (fun t => α ≫ t ≫ inv β) heq'
  simpa only [φ, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
/-- If `p` is a predeformation category over `C_{Λ, k}`, then so is
`residueChangeOver p` over `C_{Λ, l}`. -/
instance instIsPredeformationCategory [IsPredeformationCategory p] :
    IsPredeformationCategory (residueChangeOver Λ k l p) := by
  let u := residueChangeFunctor Λ k l
  let q := residueChangeOver Λ k l p
  let r := residueChangeResidueIso Λ k l
  refine { nonempty_residueFiber := ?_, unique_residueHom := ?_ }
  · obtain ⟨x⟩ := IsPredeformationCategory.nonempty_residueFiber (p := p)
    let y := Chosen.pushforwardObj p r.inv x
    exact ⟨(fiberMk Λ k l p (residue Λ l)).obj y⟩
  · intro X Y
    rcases X with ⟨⟨BX, x, iX⟩, hX⟩
    rcases Y with ⟨⟨BY, y, iY⟩, hY⟩
    change BX = residue Λ l at hX
    change BY = residue Λ l at hY
    subst BX BY
    let jX := iX.symm ≪≫ r
    let jY := iY.symm ≪≫ r
    obtain ⟨φ, hφ, huniq⟩ := uniqueHomOverResidue Λ k p jX jY
    have hφmap : p.map φ = iX.inv ≫ iY.hom := by
      letI := hφ
      simpa [jX, jY, r] using (IsHomLift.fac' p (jX.hom ≫ jY.inv) φ)
    let ψ : (⟨residue Λ l, x, iX⟩ : residueChangeTotal Λ k l p) ⟶
        ⟨residue Λ l, y, iY⟩ :=
      { fst := 𝟙 _
        snd := φ
        w := by rw [hφmap]; simp [u] }
    have hψ : q.IsHomLift (𝟙 (residue Λ l)) ψ := by
      change q.IsHomLift (q.map ψ) ψ
      exact .map _
    refine ⟨⟨⟨ψ, hψ⟩⟩, ⟨?_⟩⟩
    intro τ σ
    have hsnd (τ : {t : (⟨residue Λ l, x, iX⟩ : residueChangeTotal Λ k l p) ⟶
        ⟨residue Λ l, y, iY⟩ // q.IsHomLift (𝟙 (residue Λ l)) t}) : τ.val.snd = φ := by
      apply huniq
      have hfst : τ.val.fst = 𝟙 (residue Λ l) :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ q _ _ _ τ.val τ.property).symm
      apply IsHomLift.of_fac' p _ _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      simpa [jX, jY, r, u, hfst] using
        congrArg (fun t => iX.inv ≫ t) τ.val.w.symm
    apply Fiber.hom_ext
    apply Limits.CategoricalPullback.hom_ext
    · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ q _ _ _ τ.val τ.property).symm.trans
        (@IsHomLift.eq_of_isHomLift _ _ _ _ q _ _ _ σ.val σ.property)
    · exact (hsnd τ).trans (hsnd σ).symm

/-- If `p` satisfies Schlessinger's condition (S1), then so does
`residueChangeOver p`. -/
instance instHasSchlessingerS1 [IsFibered.InGroupoids p.op] [HasSchlessingerS1 p] :
    HasSchlessingerS1 (residueChangeOver Λ k l p) :=
  sorry

/-- If `p` satisfies Schlessinger's condition (S2), then so does
`residueChangeOver p`. -/
instance instHasSchlessingerS2 [IsFibered.InGroupoids p.op] [HasSchlessingerS2 p] :
    HasSchlessingerS2 (residueChangeOver Λ k l p) :=
  sorry

/-- If `p` satisfies the Rim-Schlessinger condition (RS), then so does
`residueChangeOver p`. -/
instance instHasRimSchlessinger [HasRimSchlessinger p] :
    HasRimSchlessinger (residueChangeOver Λ k l p) :=
  sorry

end residueChangeOver

end ArtinianLocalAlgCat
