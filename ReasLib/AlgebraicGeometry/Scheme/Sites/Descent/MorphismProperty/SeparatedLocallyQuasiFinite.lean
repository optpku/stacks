module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

noncomputable section

namespace Scheme.DescentData

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] overPseudofunctor
  LocallyDiscrete.mkPseudofunctor pseudofunctorOfIsLocallyDiscrete
  Cat.of Bundled.of Functor.toCatHom Quiver.Hom.toLoc
set_option allowUnsafeReducibility false

variable {S X : Scheme.{u}} (p : X ⟶ S)
  (D : Scheme.DescentData (fun _ : PUnit ↦ X) (fun _ ↦ p))

/-- The subset in the proof of Tag 02W8: transport the inverse image of `U`
along the actual overlap isomorphism, then project to the other component.
The definition does not choose an invariant neighborhood. -/
def saturationSet (U : (D.obj PUnit.unit).left.Opens) :
    Set (D.obj PUnit.unit).left :=
  Affine.transport p D ''
    (pullback.fst ((D.obj PUnit.unit).hom ≫ p) p ⁻¹' (U : Set _))

/-- Naturality of an overlap evaluated on a scheme-valued point. Both sides use
the original descent morphisms, with the canonical pullback comparisons. -/
theorem overlap_eval {T T' : Scheme.{u}} (q : T ⟶ S) (q' : T' ⟶ S)
    (a b : T ⟶ X) (a' b' : T' ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q)
    (ha' : a' ≫ p = q') (hb' : b' ≫ p = q')
    (t : T' ⟶ T) (hq : t ≫ q = q') (hta : t ≫ a = a') (htb : t ≫ b = b')
    (v : T' ⟶ (D.obj PUnit.unit).left) (hv : v ≫ (D.obj PUnit.unit).hom = a') :
    pullback.lift (f := (D.obj PUnit.unit).hom) (g := a) v t (hv.trans hta.symm) ≫
        (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ≫
        pullback.fst (D.obj PUnit.unit).hom b =
      pullback.lift (f := (D.obj PUnit.unit).hom) (g := a') v (𝟙 T') (by simpa using hv) ≫
        (D.hom q' (i₁ := PUnit.unit) (i₂ := PUnit.unit) a' b' ha' hb').left ≫
        pullback.fst (D.obj PUnit.unit).hom b' := by
  let g : (D.obj PUnit.unit).left ⟶ X := (D.obj PUnit.unit).hom
  let α : (Over.pullback a).obj (D.obj PUnit.unit) ⟶
      (Over.pullback b).obj (D.obj PUnit.unit) :=
    D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  let c := Scheme.overPseudofunctor.mapComp' a.op.toLoc t.op.toLoc a'.op.toLoc
    (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, hta])
  let k : T' ⟶ pullback g a' := pullback.lift v (𝟙 T') (by simpa [g] using hv)
  let j : T' ⟶ pullback g a := pullback.lift v t (hv.trans hta.symm)
  have hjf : j ≫ pullback.fst g a = v := pullback.lift_fst ..
  have hjs : j ≫ pullback.snd g a = t := pullback.lift_snd ..
  have hc : (c.hom.toNatTrans.app (D.obj PUnit.unit)).left ≫
      pullback.fst (pullback.snd g a) t ≫ pullback.fst g a = pullback.fst g a' :=
    QuasiAffineHom.AffineEnvelopeDescent.canonicalComparison_fst a (D.obj PUnit.unit) a' t hta
  have he : k ≫ (c.hom.toNatTrans.app (D.obj PUnit.unit)).left ≫
      pullback.fst (pullback.snd g a) t = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hc, hjf]
      exact pullback.lift_fst ..
    · rw [Category.assoc, Category.assoc, pullback.condition]
      have hw := Over.w (c.hom.toNatTrans.app (D.obj PUnit.unit))
      change (c.hom.toNatTrans.app (D.obj PUnit.unit)).left ≫
        pullback.snd (pullback.snd g a) t = pullback.snd g a' at hw
      rw [← Category.assoc _ _ t, hw]
      rw [hjs, ← Category.assoc,
        show k ≫ pullback.snd g a' = 𝟙 T' from pullback.lift_snd .., Category.id_comp]
  have hn := D.pullHom_hom t q q' hq (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    a b ha hb a' b' hta htb
  symm
  rw [← hn]
  change k ≫
    ((c.hom.toNatTrans.app (D.obj PUnit.unit)).left ≫
      ((Over.pullback t).map α).left ≫
      ((Scheme.overPseudofunctor.mapComp' b.op.toLoc t.op.toLoc b'.op.toLoc
        (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, htb])).inv.toNatTrans.app
          (D.obj PUnit.unit)).left) ≫ pullback.fst g b' = _
  simp only [Category.assoc]
  rw [QuasiAffineHom.AffineEnvelopeDescent.canonicalComparison_inv_fst
    b (D.obj PUnit.unit) b' t htb]
  change k ≫ (c.hom.toNatTrans.app (D.obj PUnit.unit)).left ≫
    pullback.lift (pullback.fst (pullback.snd g a) t ≫ α.left)
      (pullback.snd (pullback.snd g a) t) _ ≫
      pullback.fst (pullback.snd g b) t ≫ pullback.fst g b =
    j ≫ α.left ≫ pullback.fst g b
  rw [pullback.lift_fst_assoc]
  simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ α.left ≫ pullback.fst g b) he

/-- Evaluate transport on a scheme-valued point by the original overlap on that test
scheme. This also records the naturality used to restrict to saturated opens. -/
theorem transport_eq_overlap {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q)
    (v : T ⟶ (D.obj PUnit.unit).left) (hv : v ≫ (D.obj PUnit.unit).hom = a) :
    pullback.lift (f := (D.obj PUnit.unit).hom ≫ p) (g := p) v b
        (by rw [← Category.assoc, hv, ha, hb]) ≫ Affine.transport p D =
      pullback.lift (f := (D.obj PUnit.unit).hom) (g := a) v (𝟙 T) (by simpa using hv) ≫
        (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ≫
        pullback.fst (D.obj PUnit.unit).hom b := by
  let g : (D.obj PUnit.unit).left ⟶ X := (D.obj PUnit.unit).hom
  let t : T ⟶ pullback p p := pullback.lift a b (ha.trans hb.symm)
  let r : T ⟶ pullback (g ≫ p) p :=
    pullback.lift v b (by rw [← Category.assoc, hv, ha, hb])
  let j : T ⟶ pullback g (pullback.fst p p) :=
    pullback.lift v t (hv.trans (pullback.lift_fst ..).symm)
  have hjf : j ≫ pullback.fst g (pullback.fst p p) = v := pullback.lift_fst ..
  have hjs : j ≫ pullback.snd g (pullback.fst p p) = t := pullback.lift_snd ..
  have hrf : r ≫ pullback.fst (g ≫ p) p = v := pullback.lift_fst ..
  have hrs : r ≫ pullback.snd (g ≫ p) p = b := pullback.lift_snd ..
  have hif : (pullbackRightPullbackFstIso p p g).inv ≫
      pullback.fst g (pullback.fst p p) = pullback.fst (g ≫ p) p :=
    pullbackRightPullbackFstIso_inv_fst p p g
  have hisf : (pullbackRightPullbackFstIso p p g).inv ≫
      pullback.snd g (pullback.fst p p) ≫ pullback.fst p p =
      pullback.fst (g ≫ p) p ≫ g := pullbackRightPullbackFstIso_inv_snd_fst p p g
  have hiss : (pullbackRightPullbackFstIso p p g).inv ≫
      pullback.snd g (pullback.fst p p) ≫ pullback.snd p p =
      pullback.snd (g ≫ p) p := pullbackRightPullbackFstIso_inv_snd_snd p p g
  have he : j = r ≫ (pullbackRightPullbackFstIso p p g).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, hif, hrf, hjf]
    · change j ≫ pullback.snd g (pullback.fst p p) =
        r ≫ (pullbackRightPullbackFstIso p p g).inv ≫ pullback.snd g (pullback.fst p p)
      apply pullback.hom_ext
      · calc
          (j ≫ pullback.snd g (pullback.fst p p)) ≫ pullback.fst p p =
              t ≫ pullback.fst p p := by rw [hjs]
          _ = a := pullback.lift_fst ..
          _ = v ≫ g := hv.symm
          _ = (r ≫ pullback.fst (g ≫ p) p) ≫ g := by rw [hrf]
          _ = (r ≫ (pullbackRightPullbackFstIso p p g).inv ≫
              pullback.snd g (pullback.fst p p)) ≫ pullback.fst p p := by
            simpa only [Category.assoc] using (congrArg (fun m ↦ r ≫ m) hisf).symm
      · calc
          (j ≫ pullback.snd g (pullback.fst p p)) ≫ pullback.snd p p =
              t ≫ pullback.snd p p := by rw [hjs]
          _ = b := pullback.lift_snd ..
          _ = r ≫ pullback.snd (g ≫ p) p := hrs.symm
          _ = (r ≫ (pullbackRightPullbackFstIso p p g).inv ≫
              pullback.snd g (pullback.fst p p)) ≫ pullback.snd p p := by
            simpa only [Category.assoc] using (congrArg (fun m ↦ r ≫ m) hiss).symm
  have h := overlap_eval p D (pullback.fst p p ≫ p) q
    (pullback.fst p p) (pullback.snd p p) a b rfl
    (pullback.condition (f := p) (g := p)).symm ha hb t
    (by simp [t, ha]) (pullback.lift_fst ..) (pullback.lift_snd ..) v hv
  change j ≫ (D.hom (pullback.fst p p ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    (pullback.fst p p) (pullback.snd p p) rfl
      (pullback.condition (f := p) (g := p)).symm).left ≫
        pullback.fst g (pullback.snd p p) = _ at h
  rw [he] at h
  change r ≫ ((pullbackRightPullbackFstIso p p g).inv ≫
    (D.hom (pullback.fst p p ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      (pullback.fst p p) (pullback.snd p p) rfl
      (pullback.condition (f := p) (g := p)).symm).left ≫
      pullback.fst g (pullback.snd p p)) = _
  simpa only [Category.assoc] using h

/-- Transport along the diagonal is the identity; this is the unit law of `D`. -/
theorem transport_unit :
    pullback.lift (𝟙 (D.obj PUnit.unit).left) (D.obj PUnit.unit).hom (by simp) ≫
      Affine.transport p D = 𝟙 _ := by
  have h := transport_eq_overlap p D ((D.obj PUnit.unit).hom ≫ p)
    (D.obj PUnit.unit).hom (D.obj PUnit.unit).hom rfl rfl (𝟙 _) (by simp)
  rw [D.hom_self ((D.obj PUnit.unit).hom ≫ p) (i := PUnit.unit)
    (D.obj PUnit.unit).hom rfl] at h
  let g : (D.obj PUnit.unit).left ⟶ X := (D.obj PUnit.unit).hom
  let k : (D.obj PUnit.unit).left ⟶ pullback g g := pullback.lift (𝟙 _) (𝟙 _) (by simp)
  change _ = k ≫ 𝟙 (pullback g g) ≫ pullback.fst g g at h
  calc
    _ = k ≫ 𝟙 (pullback g g) ≫ pullback.fst g g := h
    _ = k ≫ pullback.fst g g :=
      congrArg (fun m ↦ k ≫ m) (Category.id_comp (obj := Scheme.{u}) (pullback.fst g g))
    _ = 𝟙 _ := pullback.lift_fst ..

/-- Every point of the original open belongs to its saturation. -/
theorem le_saturationSet (U : (D.obj PUnit.unit).left.Opens) :
    (U : Set _) ⊆ saturationSet p D U := by
  intro v hv
  let δ : (D.obj PUnit.unit).left ⟶ pullback ((D.obj PUnit.unit).hom ≫ p) p :=
    pullback.lift (𝟙 _) (D.obj PUnit.unit).hom (by simp)
  refine ⟨δ v, ?_, ?_⟩
  · change pullback.fst ((D.obj PUnit.unit).hom ≫ p) p (δ v) ∈ U
    rw [← Scheme.Hom.comp_apply,
      show δ ≫ pullback.fst ((D.obj PUnit.unit).hom ≫ p) p = 𝟙 _ from pullback.lift_fst ..]
    exact hv
  · change (δ ≫ Affine.transport p D) v = v
    rw [transport_unit]
    rfl

/-- The cocycle condition closes the transport image under further transport.
The fibre product supplies a common test scheme for the two composable points. -/
theorem saturationSet_stable (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    pullback.fst (D.obj PUnit.unit).hom a ⁻¹' saturationSet p D U ⊆
      (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ⁻¹'
        (pullback.fst (D.obj PUnit.unit).hom b ⁻¹' saturationSet p D U) := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := hz
  let g : (D.obj PUnit.unit).left ⟶ X := (D.obj PUnit.unit).hom
  let α : (Over.pullback a).obj (D.obj PUnit.unit) ⟶
      (Over.pullback b).obj (D.obj PUnit.unit) :=
    D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  let R := pullback (g ≫ p) p
  let Z := pullback (Affine.transport p D) (pullback.fst g a)
  let l : Z ⟶ R := pullback.fst _ _
  let r : Z ⟶ pullback g a := pullback.snd _ _
  let v₀ := l ≫ pullback.fst (g ≫ p) p
  let v₁ := r ≫ pullback.fst g a
  let v₂ := r ≫ α.left ≫ pullback.fst g b
  let a₀ := v₀ ≫ g
  let a₁ := r ≫ pullback.snd g a ≫ a
  let a₂ := r ≫ pullback.snd g a ≫ b
  let q' := a₀ ≫ p
  have hl : l ≫ Affine.transport p D = v₁ := pullback.condition
  have hv₁ : v₁ ≫ g = a₁ := by
    dsimp [v₁, a₁]
    rw [Category.assoc, pullback.condition]
  have hl₁ : l ≫ pullback.snd (g ≫ p) p = a₁ := by
    calc
      _ = (l ≫ Affine.transport p D) ≫ g := by rw [Category.assoc, Affine.transport_over]
      _ = v₁ ≫ g := by rw [hl]
      _ = a₁ := hv₁
  have ha₁ : a₁ ≫ p = q' := by
    calc
      a₁ ≫ p = l ≫ pullback.snd (g ≫ p) p ≫ p := by rw [← hl₁, Category.assoc]
      _ = l ≫ pullback.fst (g ≫ p) p ≫ (g ≫ p) := by rw [← pullback.condition]
      _ = q' := by simp only [q', a₀, v₀, Category.assoc]
  have ha₂ : a₂ ≫ p = q' := by
    calc
      a₂ ≫ p = r ≫ pullback.snd g a ≫ q := by simp only [a₂, Category.assoc, hb]
      _ = a₁ ≫ p := by simp only [a₁, Category.assoc, ha]
      _ = q' := ha₁
  let β₀₁ : (Over.pullback a₀).obj (D.obj PUnit.unit) ⟶
      (Over.pullback a₁).obj (D.obj PUnit.unit) := D.hom q' a₀ a₁ rfl ha₁
  let β₁₂ : (Over.pullback a₁).obj (D.obj PUnit.unit) ⟶
      (Over.pullback a₂).obj (D.obj PUnit.unit) := D.hom q' a₁ a₂ ha₁ ha₂
  let β₀₂ : (Over.pullback a₀).obj (D.obj PUnit.unit) ⟶
      (Over.pullback a₂).obj (D.obj PUnit.unit) := D.hom q' a₀ a₂ rfl ha₂
  let s₀ : Z ⟶ pullback g a₀ := pullback.lift v₀ (𝟙 Z) (by simp [a₀])
  let s₁ : Z ⟶ pullback g a₁ := pullback.lift v₁ (𝟙 Z) (by simpa using hv₁)
  have hu : pullback.lift v₀ a₁
      (by simpa only [q', a₀, Category.assoc] using ha₁.symm) = l := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]; rfl
    · simpa only [pullback.lift_snd] using hl₁.symm
  have hs₀₁ : s₀ ≫ β₀₁.left = s₁ := by
    apply pullback.hom_ext
    · change (s₀ ≫ β₀₁.left) ≫ pullback.fst g a₁ = s₁ ≫ pullback.fst g a₁
      rw [show s₁ ≫ pullback.fst g a₁ = v₁ from pullback.lift_fst ..]
      have h := transport_eq_overlap p D q' a₀ a₁ rfl ha₁ v₀ rfl
      rw [hu] at h
      change l ≫ Affine.transport p D = s₀ ≫ β₀₁.left ≫ pullback.fst g a₁ at h
      calc
        (s₀ ≫ β₀₁.left) ≫ pullback.fst g a₁ = s₀ ≫ β₀₁.left ≫ pullback.fst g a₁ :=
          Category.assoc ..
        _ = l ≫ Affine.transport p D := h.symm
        _ = v₁ := hl
    · change (s₀ ≫ β₀₁.left) ≫ pullback.snd g a₁ = s₁ ≫ pullback.snd g a₁
      have hβ : β₀₁.left ≫ pullback.snd g a₁ = pullback.snd g a₀ := Over.w β₀₁
      rw [Category.assoc, hβ]
      exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
  have hs₁₂ : s₁ ≫ β₁₂.left ≫ pullback.fst g a₂ = v₂ := by
    let t := r ≫ pullback.snd g a
    have htq : t ≫ q = q' := by simpa only [t, a₁, Category.assoc, ha] using ha₁
    have hta : t ≫ a = a₁ := by simp only [t, a₁, Category.assoc]
    have htb : t ≫ b = a₂ := by simp only [t, a₂, Category.assoc]
    have h := overlap_eval p D q q' a b a₁ a₂ ha hb ha₁ ha₂ t htq hta htb v₁ hv₁
    have hr : pullback.lift v₁ t (hv₁.trans hta.symm) = r := by
      apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd] <;> rfl
    rw [hr] at h
    exact h.symm
  let k : Z ⟶ R := pullback.lift v₀ a₂
    (by simpa only [q', a₀, Category.assoc] using ha₂.symm)
  have hk : k ≫ Affine.transport p D = v₂ := by
    have h := transport_eq_overlap p D q' a₀ a₂ rfl ha₂ v₀ rfl
    change k ≫ Affine.transport p D = s₀ ≫ β₀₂.left ≫ pullback.fst g a₂ at h
    have hc : β₀₁.left ≫ β₁₂.left = β₀₂.left :=
      congrArg Over.Hom.left (D.hom_comp q' (i₁ := PUnit.unit) (i₂ := PUnit.unit)
        (i₃ := PUnit.unit) a₀ a₁ a₂ rfl ha₁ ha₂)
    rw [← hc] at h
    simp only [← Category.assoc] at h
    rw [hs₀₁] at h
    calc
      k ≫ Affine.transport p D = s₁ ≫ β₁₂.left ≫ pullback.fst g a₂ := by
        simpa only [Category.assoc] using h
      _ = v₂ := hs₁₂
  obtain ⟨t₀, htl, htr⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Affine.transport p D) (g := pullback.fst g a) w z hwz
  refine ⟨k t₀, ?_, ?_⟩
  · change (k ≫ pullback.fst (g ≫ p) p) t₀ ∈ U
    rw [show k ≫ pullback.fst (g ≫ p) p = v₀ from pullback.lift_fst ..]
    change pullback.fst (g ≫ p) p (l t₀) ∈ U
    rw [htl]
    exact hw
  · change (k ≫ Affine.transport p D) t₀ = (α.left ≫ pullback.fst g b) z
    rw [hk]
    change (α.left ≫ pullback.fst g b) (r t₀) = _
    rw [htr]

/-- The transport image is invariant under all original overlap comparisons.
The reverse inclusion uses the explicitly reversed overlap, not a chosen inverse. -/
theorem saturationSet_preimage (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ⁻¹'
        (pullback.fst (D.obj PUnit.unit).hom b ⁻¹' saturationSet p D U) =
      pullback.fst (D.obj PUnit.unit).hom a ⁻¹' saturationSet p D U := by
  apply Set.Subset.antisymm
  · intro z hz
    have h := saturationSet_stable p D U q b a hb ha hz
    have hi : (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ≫
        (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) b a hb ha).left = 𝟙 _ :=
      congrArg Over.Hom.left (D.iso q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).hom_inv_id
    change pullback.fst (D.obj PUnit.unit).hom a
      (((D.hom q a b ha hb).left ≫ (D.hom q b a hb ha).left) z) ∈ saturationSet p D U at h
    rw [hi] at h
    exact h
  · exact saturationSet_stable p D U q a b ha hb

/-- For an fppf singleton the transport projection is open. The local
finite-presentation assumption concerns the covering map only. -/
theorem isOpenMap_transport [Flat p] [LocallyOfFinitePresentation p] :
    IsOpenMap (Affine.transport p D) := by
  letI : IsIso
      (D.hom (pullback.fst p p ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
        (pullback.fst p p) (pullback.snd p p) rfl
        (pullback.condition (f := p) (g := p)).symm).left :=
    ((Over.forget (pullback p p)).mapIso
      (D.iso (pullback.fst p p ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
        (pullback.fst p p) (pullback.snd p p) rfl
        (pullback.condition (f := p) (g := p)).symm)).isIso_hom
  haveI : Flat (Affine.transport p D) := by
    dsimp [Affine.transport]
    infer_instance
  haveI : LocallyOfFinitePresentation (Affine.transport p D) := by
    dsimp [Affine.transport]
    infer_instance
  exact (Affine.transport p D).isOpenMap

/-- The explicit transport image is open for an fppf singleton. -/
theorem isOpen_saturationSet [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) : IsOpen (saturationSet p D U) :=
  isOpenMap_transport p D _
    (U.isOpen.preimage (pullback.fst ((D.obj PUnit.unit).hom ≫ p) p).continuous)

/-- The open subset underlying the saturated neighborhood in Tag 02W8. -/
def saturation [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) : (D.obj PUnit.unit).left.Opens :=
  ⟨saturationSet p D U, isOpen_saturationSet p D U⟩

/-- For a quasi-compact covering map, the saturation of a quasi-compact open
is quasi-compact. No finiteness assumption on the component morphism is used. -/
theorem isCompact_saturationSet [QuasiCompact p]
    (U : (D.obj PUnit.unit).left.Opens)
    (hU : IsCompact (U : Set (D.obj PUnit.unit).left)) :
    IsCompact (saturationSet p D U) :=
  ((pullback.fst ((D.obj PUnit.unit).hom ≫ p) p).isCompact_preimage hU).image
    (Affine.transport p D).continuous

/-- The structure map of the explicit saturated open. -/
def saturationMap [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) : (saturation p D U).toScheme ⟶ X :=
  (saturation p D U).ι ≫ (D.obj PUnit.unit).hom

/-- Restrict the supplied datum to the actual saturated open. Its overlaps are
restrictions of `D.hom`, rather than isomorphisms chosen from effectivity. -/
def saturationDatum [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) :
    Scheme.DescentData (fun _ : PUnit ↦ X) (fun _ ↦ p) :=
  OpenRestriction.datum p D (saturation p D U) (saturationSet_preimage p D U)

/-- The component structure map is exactly `saturationMap`. -/
@[simp] theorem saturationDatum_obj_hom [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) (i : PUnit) :
    ((saturationDatum p D U).obj i).hom = saturationMap p D U := rfl

/-- The inclusion of the saturated open is a morphism of the actual descent data. -/
def saturationInclusion [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) : saturationDatum p D U ⟶ D :=
  OpenRestriction.toOriginal p D (saturation p D U) (saturationSet_preimage p D U)

@[simp] theorem saturationInclusion_hom [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) :
    ((saturationInclusion p D U).hom PUnit.unit).left = (saturation p D U).ι := rfl

/-- The restricted comparison agrees with the original comparison after inclusion. -/
theorem saturationDatum_hom_inclusion [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map ((saturationInclusion p D U).hom PUnit.unit) =
      (Over.pullback a).map ((saturationInclusion p D U).hom PUnit.unit) ≫
        D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb :=
  ((saturationInclusion p D U).comm q a b ha hb).symm

/-- The restricted overlaps have the original datum's unit law. -/
theorem saturationDatum_hom_self [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = q) :
    (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a a ha ha = 𝟙 _ :=
  (saturationDatum p D U).hom_self q a ha

/-- The restricted overlaps have the original datum's cocycle law. -/
theorem saturationDatum_hom_comp [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a b c : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) (hc : c ≫ p = q) :
    (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) b c hb hc =
      (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a c ha hc :=
  (saturationDatum p D U).hom_comp q a b c ha hb hc

/-- The restricted comparison commutes with arbitrary changes of test scheme. -/
theorem saturationDatum_pullHom [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens)
    {T T' : Scheme.{u}} (q : T ⟶ S) (q' : T' ⟶ S)
    (a b : T ⟶ X) (a' b' : T' ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q)
    (t : T' ⟶ T) (hq : t ≫ q = q') (hta : t ≫ a = a') (htb : t ≫ b = b') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Scheme.overPseudofunctor)
        ((saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)
        t a' b' hta htb =
      (saturationDatum p D U).hom q' (i₁ := PUnit.unit) (i₂ := PUnit.unit) a' b'
        (by rw [← hta, Category.assoc, ha, hq])
        (by rw [← htb, Category.assoc, hb, hq]) :=
  (saturationDatum p D U).pullHom_hom t q q' hq a b ha hb a' b' hta htb

/-- The inverse of the restricted isomorphism is the restriction of the reversed
original overlap, as prescribed by the descent datum. -/
theorem saturationDatum_iso_inv [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    ((saturationDatum p D U).iso q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).inv =
      (saturationDatum p D U).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) b a hb ha := rfl

/-- The original open embeds in its explicit saturated open. -/
def toSaturation [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) : U.toScheme ⟶ (saturation p D U).toScheme :=
  (D.obj PUnit.unit).left.homOfLE (le_saturationSet p D U)

@[reassoc (attr := simp)] theorem toSaturation_ι [Flat p] [LocallyOfFinitePresentation p]
    (U : (D.obj PUnit.unit).left.Opens) :
    toSaturation p D U ≫ (saturation p D U).ι = U.ι :=
  Scheme.homOfLE_ι _ _

/-- Zariski's Main Theorem applies to the actual saturated open. Local
finite type is retained separately from mathlib's `LocallyQuasiFinite`. -/
theorem quasiAffine_saturationMap [IsAffine S] [IsAffine X]
    [Flat p] [LocallyOfFinitePresentation p]
    [IsSeparated (D.obj PUnit.unit).hom]
    [LocallyOfFiniteType (D.obj PUnit.unit).hom]
    [LocallyQuasiFinite (D.obj PUnit.unit).hom]
    (U : (D.obj PUnit.unit).left.Opens)
    (hU : IsCompact (U : Set (D.obj PUnit.unit).left)) :
    QuasiAffineHom (saturationMap p D U) := by
  haveI : CompactSpace (saturation p D U).toScheme :=
    isCompact_iff_compactSpace.mp (isCompact_saturationSet p D U hU)
  haveI : QuasiCompact (saturationMap p D U) := inferInstance
  haveI : IsSeparated (saturationMap p D U) := by
    dsimp [saturationMap]
    infer_instance
  haveI : LocallyOfFiniteType (saturationMap p D U) := by
    dsimp [saturationMap]
    infer_instance
  haveI : LocallyQuasiFinite (saturationMap p D U) := by
    dsimp [saturationMap]
    infer_instance
  haveI : Scheme.Hom.QuasiFinite (saturationMap p D U) :=
    Scheme.Hom.quasiFinite_of_quasiCompact_of_locallyOfFiniteType_of_locallyQuasiFinite
      _ inferInstance inferInstance inferInstance
  exact Scheme.Hom.QuasiFinite.quasiAffine _

/-- Each affine open supplies an effective quasi-affine saturated open subdatum.
The witnesses are the existing affine-envelope construction, followed by the actual
open-chart gluing construction of `IsEffective.ofLocally`. -/
theorem isEffective_of_separated_locallyQuasiFinite
    (E : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ p))
    [IsAffine S] [IsAffine X]
    [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    [IsSeparated (E.obj PUnit.unit).hom]
    [LocallyOfFiniteType (E.obj PUnit.unit).hom]
    [LocallyQuasiFinite (E.obj PUnit.unit).hom] : E.IsEffective := by
  apply IsEffective.ofLocally p E
  intro v
  obtain ⟨U, hU, hv, _⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) (by trivial)
  refine ⟨saturationDatum p E U, saturationInclusion p E U, ?_, ?_, ?_⟩
  · change IsOpenImmersion (saturation p E U).ι
    infer_instance
  · change v ∈ Set.range (saturation p E U).ι
    rw [Scheme.Opens.range_ι]
    exact le_saturationSet p E U hv
  · apply QuasiAffineHom.SingleCover.isEffective p (saturationDatum p E U)
    change QuasiAffineHom (saturationMap p E U)
    exact quasiAffine_saturationMap p E U hU.isCompact

end Scheme.DescentData

end

namespace Scheme
namespace Hom
namespace FiniteType

/-- Scheme descent data whose component structure morphisms are separated, locally of finite
type, and locally quasi-finite are effective for fppf coverings. -/
theorem separatedLocallyQuasiFinite_satisfiesDescentFppf :
    MorphismProperty.SatisfiesDescent
      ((@IsSeparated ⊓ @LocallyOfFiniteType ⊓ @LocallyQuasiFinite) :
        MorphismProperty Scheme.{u}) .fppf := by
  let P : MorphismProperty Scheme.{u} := @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @LocallyQuasiFinite
  letI : P.IsStableUnderFiniteCoproducts :=
    { isStableUnderCoproductsOfShape := fun J _ ↦
      MorphismProperty.IsStableUnderCoproductsOfShape.mk P J (by
        intro V W _ _ f hf
        rw [MorphismProperty.iff_of_zeroHypercover_target (P := P) (sigmaOpenCover W)]
        change ∀ i : J, P (pullback.snd (Limits.Sigma.map f) (Sigma.ι W i))
        intro i
        have hpb : IsPullback (Sigma.ι V i) (f i) (Limits.Sigma.map f) (Sigma.ι W i) := by
          apply ((FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct W))
            (Cofan.mk (∐ V) (Sigma.ι V)) (Discrete.natTrans (fun j ↦ f j.as))
            (Limits.Sigma.map f)
            (NatTrans.ext (funext fun ⟨j⟩ ↦ (Limits.Sigma.ι_map f j).symm))
            (.of_discrete _)).mp ⟨coproductIsCoproduct V⟩ ⟨i⟩
        change P (pullback.snd (Limits.Sigma.map f) (Sigma.ι W i))
        rw [← hpb.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso (P := P)]
        exact hf i) }
  change P.SatisfiesDescent .fppf
  apply MorphismProperty.SatisfiesDescent.of_affine _ .fppf
    (by intro h; cases h)
  intro X S _ _ p hp D hD
  have hp' : Function.Surjective p.base ∧ (Flat p ∧ LocallyOfFinitePresentation p) :=
    (Scheme.singleton_mem_precoverage_iff _ p).mp hp
  letI : Surjective p := ⟨hp'.1⟩
  letI : Flat p := hp'.2.1
  letI : LocallyOfFinitePresentation p := hp'.2.2
  rcases hD with ⟨⟨hsep, hft⟩, hqf⟩
  letI := hsep
  letI := hft
  letI := hqf
  exact Scheme.DescentData.isEffective_of_separated_locallyQuasiFinite p D

end FiniteType
end Hom
end Scheme
end AlgebraicGeometry
