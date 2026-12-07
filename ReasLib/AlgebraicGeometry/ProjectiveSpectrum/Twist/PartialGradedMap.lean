module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Algebra

/-! # Fraction-induced Serre maps on the natural projective domain -/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

variable {A B : Type u} [CommRing A] [CommRing B]
variable {𝒜 : ℕ → Submodule ℤ A} {ℬ : ℕ → Submodule ℤ B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Denominators outside the inverse-image prime remain outside the target prime. -/
theorem partial_maps_primeCompl (ψ : 𝒜 →+*ᵍ ℬ) (x : (projMapDomain ψ).toScheme) :
    ∀ s : ((projMapMap ψ) x).asHomogeneousIdeal.toIdeal.primeCompl,
      ψ (s : A) ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl := sorry

/-- The open of the ambient target on which inverse-image sections are evaluated. -/
def partialSectionOpen (ψ : 𝒜 →+*ᵍ ℬ) (U : (Proj 𝒜).Opens) : (Proj ℬ).Opens :=
  (projMapDomain ψ).ι ''ᵁ (projMapMap ψ ⁻¹ᵁ U)

/-- Apply the homogeneous-fraction map pointwise on the genuine partial domain. -/
def partialPointFamily (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : sections 𝒜 (regularShift 𝒜 n) U) :
    PointFamily ℬ (regularShift ℬ n) (partialSectionOpen ψ U) :=
  fun x ↦
    let y : (projMapDomain ψ).toScheme :=
      ⟨x.1, (projMapDomain ψ).ι_image_le _ x.2⟩
    localizedTwistMap ψ (((projMapMap ψ) y).asHomogeneousIdeal.toIdeal.primeCompl)
      x.1.asHomogeneousIdeal.toIdeal.primeCompl (partial_maps_primeCompl ψ y) n
      (s.1 ⟨projMapMap ψ y,
        ((projMapDomain ψ).mem_ι_image_iff (x := y)
          (V := projMapMap ψ ⁻¹ᵁ U)).mp x.2⟩)

/-- Fraction-induced point families are locally represented by homogeneous fractions. -/
theorem partialPointFamily_isLocallyRepresentable (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (Proj 𝒜).Opens) (s : sections 𝒜 (regularShift 𝒜 n) U) :
    IsLocallyRepresentable ℬ (regularShift ℬ n) (partialSectionOpen ψ U)
      (partialPointFamily ψ n U s) := sorry

/-- The section map on the image open sends each fraction to its image fraction. -/
def partialSectionMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    (twistingSheaf ℬ n).val.obj (op (partialSectionOpen ψ U)) :=
  ⟨partialPointFamily ψ n U s, partialPointFamily_isLocallyRepresentable ψ n U s⟩

/-- The section maps are additive and linear for the direct-image scalar action. -/
theorem partialDirectImageApp_laws (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens) :
    (∀ s t, partialSectionMap ψ n U (s + t) =
      partialSectionMap ψ n U s + partialSectionMap ψ n U t) ∧
    (let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((twistingSheaf ℬ n).restrict (projMapDomain ψ).ι)).val.obj (op U)
    ∀ (r : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) s,
      partialSectionMap ψ n U (r • s) =
        @SMul.smul _ N N.isModule.toSMul r (partialSectionMap ψ n U s)) := sorry

/-- Linearize the actual fraction map with the direct-image module structures. -/
def partialDirectImageApp (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ) :
    (twistingSheaf 𝒜 n).val.obj U ⟶
      ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((twistingSheaf ℬ n).restrict (projMapDomain ψ).ι)).val.obj U :=
  let M := (twistingSheaf 𝒜 n).val.obj U
  let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
    ((twistingSheaf ℬ n).restrict (projMapDomain ψ).ι)).val.obj U
  @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
    M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
    { toFun := partialSectionMap ψ n U.unop
      map_add' := (partialDirectImageApp_laws ψ n U.unop).1
      map_smul' := (partialDirectImageApp_laws ψ n U.unop).2 }

/-- Fraction maps commute with restriction of sections. -/
theorem partialDirectImageHom_naturality (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    {U V : ((Proj 𝒜).Opens)ᵒᵖ} (i : U ⟶ V) :
    (twistingSheaf 𝒜 n).val.map i ≫
      (ModuleCat.restrictScalars ((Proj 𝒜).ringCatSheaf.obj.map i).hom).map
        (partialDirectImageApp ψ n V) =
      partialDirectImageApp ψ n U ≫
        ((Scheme.Modules.pushforward (projMapMap ψ)).obj
          ((twistingSheaf ℬ n).restrict (projMapDomain ψ).ι)).val.map i := sorry

/-- The sheaf morphism to direct image is assembled from homogeneous-fraction maps. -/
def partialDirectImageHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    twistingSheaf 𝒜 n ⟶ (Scheme.Modules.pushforward (projMapMap ψ)).obj
      ((twistingSheaf ℬ n).restrict (projMapDomain ψ).ι) where
  val :=
    { app := partialDirectImageApp ψ n
      naturality := fun {_ _} i ↦ partialDirectImageHom_naturality ψ n i }

/-- The integral Serre comparison on the natural domain is adjoint to the fraction map. -/
def partialHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (projMapMap ψ)).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback (projMapDomain ψ).ι).obj (twistingSheaf ℬ n) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (projMapMap ψ)).homEquiv _ _).symm
      (partialDirectImageHom ψ n) ≫
    (Scheme.Modules.restrictFunctorIsoPullback (projMapDomain ψ).ι).hom.app
      (twistingSheaf ℬ n)

/-- The adjoint section map agrees with the specified pointwise fraction construction. -/
theorem partialHom_spec (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    ((((Scheme.Modules.pullbackPushforwardAdjunction (projMapMap ψ)).homEquiv _ _)
      (partialHom ψ n ≫
        (Scheme.Modules.restrictFunctorIsoPullback (projMapDomain ψ).ι).inv.app
          (twistingSheaf ℬ n))).val.app (op U)).hom s =
      partialSectionMap ψ n U s := sorry

/-- The fraction comparison preserves the unit and multiplication in all integral degrees. -/
theorem partialHom_isGraded (ψ : 𝒜 →+*ᵍ ℬ) (U : (Proj 𝒜).Opens) :
    partialSectionMap ψ 0 U (CanonicalAlgebra.one 𝒜 (op U)) =
      CanonicalAlgebra.one ℬ (op (partialSectionOpen ψ U)) ∧
    ∀ (n m : ℤ) (s : (twistingSheaf 𝒜 n).val.obj (op U))
      (t : (twistingSheaf 𝒜 m).val.obj (op U)),
      partialSectionMap ψ (n + m) U (CanonicalAlgebra.mulSection 𝒜 (op U) n m s t) =
        CanonicalAlgebra.mulSection ℬ (op (partialSectionOpen ψ U)) n m
          (partialSectionMap ψ n U s) (partialSectionMap ψ m U t) := sorry

end AlgebraicGeometry.Proj.AssociatedModule.GradedMap


namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

section LocalTarget

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
variable [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Restrict a target homogeneous section to an arbitrary open. -/
def targetSection (target : ProjTwistAlgebra ℬ) (U : (Proj ℬ).Opens)
    {k : ℕ} (a : ℬ k) : (target.algebra.obj (k : ℤ)).val.obj (op U) :=
  ((target.algebra.obj (k : ℤ)).val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
    ((target.sectionMap k).hom a)

/-- The fixed linear map whose inverse supplies the inverse of a homogeneous section.
There is no choice of a trivialization or of an isomorphism here. -/
def targetDenominatorMul (target : ProjTwistAlgebra ℬ) {d : ℕ} (f : ℬ d) :
    (target.algebra.obj (-(d : ℤ))).val.obj (op (Proj.basicOpen ℬ (f : B))) ⟶
      (target.algebra.obj 0).val.obj (op (Proj.basicOpen ℬ (f : B))) :=
  ModuleCat.ofHom (target.algebra.mul (op (Proj.basicOpen ℬ (f : B)))
    (d : ℤ) (-(d : ℤ)) (targetSection target _ f)) ≫ eqToHom (by simp)

/-- Cancel a homogeneous inverse, keeping degree transports explicit in the sigma type. -/
private theorem targetMul_inverse_cancel (target : ProjTwistAlgebra ℬ)
    (U : ((Proj ℬ).Opens)ᵒᵖ) (i j : ℤ)
    (s : (target.algebra.obj i).val.obj U)
    (t : (target.algebra.obj j).val.obj U)
    (hij : i + j = 0)
    (hst : HEq (target.algebra.mul U i j s t) (target.algebra.one U))
    (n : ℤ) (x : (target.algebra.obj n).val.obj U) :
    HEq (target.algebra.mul U i (j + n) s (target.algebra.mul U j n t x)) x := by
  let T : ℤ → Type u := fun n ↦ (target.algebra.obj n).val.obj U
  let p : (Σ n, T n) → (Σ n, T n) := fun a ↦
    ⟨a.1 + n, target.algebra.mul U a.1 n a.2 x⟩
  have hs : (⟨i + j, target.algebra.mul U i j s t⟩ : Σ n, T n) =
      ⟨0, target.algebra.one U⟩ := Sigma.ext hij hst
  have ha : (⟨(i + j) + n,
        target.algebra.mul U (i + j) n (target.algebra.mul U i j s t) x⟩ : Σ n, T n) =
      ⟨i + (j + n),
        target.algebra.mul U i (j + n) s (target.algebra.mul U j n t x)⟩ :=
    Sigma.ext (add_assoc i j n) (target.algebra.mul_assoc U i j n s t x)
  have hu : (⟨0 + n, target.algebra.mul U 0 n (target.algebra.one U) x⟩ : Σ n, T n) =
      ⟨n, x⟩ := Sigma.ext (zero_add n) (target.algebra.one_mul U n x)
  exact (Sigma.mk.inj_iff.mp (ha.symm.trans ((congrArg p hs).trans hu))).2


/-- Multiplication by the denominator section, before the degree-zero transport. -/
theorem targetDenominatorMul_apply (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : ℬ d)
    (x : (target.algebra.obj (-(d : ℤ))).val.obj (op (Proj.basicOpen ℬ (f : B)))) :
    HEq ((targetDenominatorMul target f).hom x)
      (target.algebra.mul (op (Proj.basicOpen ℬ (f : B)))
        (d : ℤ) (-(d : ℤ)) (targetSection target _ f) x) := by
  have cast_heq {i j : ℤ} (h : i = j)
      (z : (target.algebra.obj i).val.obj (op (Proj.basicOpen ℬ (f : B)))) :
      HEq (((eqToHom (congrArg (fun n ↦
        (target.algebra.obj n).val.obj (op (Proj.basicOpen ℬ (f : B)))) h)).hom) z) z := by
    subst j
    rfl
  exact cast_heq (add_neg_cancel (d : ℤ)) _

/-- Localization makes the specified multiplication map invertible. This uses the two-sided
inverse in `target.sectionMap_localizes`, not invertibility of every target twist. -/
theorem targetDenominatorMul_isIso (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : ℬ d) (hd : 0 < d) : IsIso (targetDenominatorMul target f) := by
  let U := op (Proj.basicOpen ℬ (f : B))
  let T : ℤ → Type u := fun n ↦ (target.algebra.obj n).val.obj U
  let s := targetSection target U.unop f
  obtain ⟨t, hst, hts⟩ := target.sectionMap_localizes d hd f
  let back : T 0 → T (-(d : ℤ)) := fun y ↦
    (add_zero (-(d : ℤ))) ▸ target.algebra.mul U (-(d : ℤ)) 0 t y
  have hf (x : T (-(d : ℤ))) :
      (⟨0, (targetDenominatorMul target f).hom x⟩ : Σ n, T n) =
        ⟨(d : ℤ) + -(d : ℤ), target.algebra.mul U (d : ℤ) (-(d : ℤ)) s x⟩ :=
    Sigma.ext (add_neg_cancel (d : ℤ)).symm (targetDenominatorMul_apply target f x)
  have hb (y : T 0) : (⟨-(d : ℤ), back y⟩ : Σ n, T n) =
      ⟨-(d : ℤ) + 0, target.algebra.mul U (-(d : ℤ)) 0 t y⟩ := by
    apply Sigma.ext (add_zero (-(d : ℤ))).symm
    exact eqRec_heq (φ := T) (add_zero (-(d : ℤ)))
      (target.algebra.mul U (-(d : ℤ)) 0 t y)
  have left : Function.LeftInverse back (targetDenominatorMul target f).hom := by
    intro x
    have hc := congrArg (fun a : Σ n, T n ↦
      (⟨-(d : ℤ) + a.1, target.algebra.mul U (-(d : ℤ)) a.1 t a.2⟩ : Σ n, T n)) (hf x)
    have hcan : (⟨-(d : ℤ) + ((d : ℤ) + -(d : ℤ)),
        target.algebra.mul U (-(d : ℤ)) ((d : ℤ) + -(d : ℤ)) t
          (target.algebra.mul U (d : ℤ) (-(d : ℤ)) s x)⟩ : Σ n, T n) =
        ⟨-(d : ℤ), x⟩ :=
      Sigma.ext (by dsimp; omega) (targetMul_inverse_cancel target U (-(d : ℤ)) (d : ℤ)
        t s (neg_add_cancel _) hts (-(d : ℤ)) x)
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((hb _).trans (hc.trans hcan))).2
  have right : Function.RightInverse back (targetDenominatorMul target f).hom := by
    intro y
    have hc := congrArg (fun a : Σ n, T n ↦
      (⟨(d : ℤ) + a.1, target.algebra.mul U (d : ℤ) a.1 s a.2⟩ : Σ n, T n)) (hb y)
    have hcan : (⟨(d : ℤ) + (-(d : ℤ) + 0),
        target.algebra.mul U (d : ℤ) (-(d : ℤ) + 0) s
          (target.algebra.mul U (-(d : ℤ)) 0 t y)⟩ : Σ n, T n) = ⟨0, y⟩ :=
      Sigma.ext (by dsimp; omega) (targetMul_inverse_cancel target U (d : ℤ) (-(d : ℤ))
        s t (add_neg_cancel _) hst 0 y)
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((hf _).trans (hc.trans hcan))).2
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨left.injective, right.surjective⟩

/-- The unique inverse section, obtained by inverting a specified morphism (D1). -/
def targetDenominatorInverse (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : ℬ d) (hd : 0 < d) :
    (target.algebra.obj (-(d : ℤ))).val.obj (op (Proj.basicOpen ℬ (f : B))) :=
  letI := targetDenominatorMul_isIso target f hd
  (inv (targetDenominatorMul target f)).hom
    (target.algebra.one (op (Proj.basicOpen ℬ (f : B))))

set_option maxHeartbeats 1200000 in
/-- The constructed inverse is two-sided and is the unique section with these properties. -/
theorem targetDenominatorInverse_spec (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : ℬ d) (hd : 0 < d) :
    let U := op (Proj.basicOpen ℬ (f : B))
    let s := targetSection target U.unop f
    let t := targetDenominatorInverse target f hd
    (HEq (target.algebra.mul U (d : ℤ) (-(d : ℤ)) s t) (target.algebra.one U) ∧
      HEq (target.algebra.mul U (-(d : ℤ)) (d : ℤ) t s) (target.algebra.one U)) ∧
    ∀ t' : (target.algebra.obj (-(d : ℤ))).val.obj U,
      HEq (target.algebra.mul U (d : ℤ) (-(d : ℤ)) s t') (target.algebra.one U) →
      HEq (target.algebra.mul U (-(d : ℤ)) (d : ℤ) t' s) (target.algebra.one U) →
      t' = t := by
  letI := targetDenominatorMul_isIso target f hd
  let F := targetDenominatorMul target f
  let U := op (Proj.basicOpen ℬ (f : B))
  have hinv : F.hom (targetDenominatorInverse target f hd) = target.algebra.one U := by
    change (inv F ≫ F).hom (target.algebra.one U) = target.algebra.one U
    rw [IsIso.inv_hom_id]
    rfl
  have hinj : Function.Injective F.hom :=
    ((ConcreteCategory.isIso_iff_bijective F).mp inferInstance).1
  obtain ⟨v, hsv, hvs⟩ := target.sectionMap_localizes d hd f
  have hv : v = targetDenominatorInverse target f hd := by
    apply hinj
    exact (eq_of_heq ((targetDenominatorMul_apply target f v).trans hsv)).trans hinv.symm
  refine ⟨⟨(targetDenominatorMul_apply target f _).symm.trans (heq_of_eq hinv), ?_⟩, ?_⟩
  · simpa only [hv, targetSection] using hvs
  · intro t' hleft _
    apply hinj
    exact (eq_of_heq ((targetDenominatorMul_apply target f t').trans hleft)).trans hinv.symm

/-- Powers of the fixed inverse section, with their integral degrees made explicit. -/
def targetInversePower (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : ℬ d) (hd : 0 < d) (m : ℕ) :
    (target.algebra.obj (-((m : ℤ) * (d : ℤ)))).val.obj
      (op (Proj.basicOpen ℬ (f : B))) := by
  induction m with
  | zero => simpa using target.algebra.one (op (Proj.basicOpen ℬ (f : B)))
  | succ m ih =>
    have e : -((m : ℤ) * (d : ℤ)) + -(d : ℤ) =
        -(((m + 1 : ℕ) : ℤ) * (d : ℤ)) := by push_cast; ring
    exact e ▸ target.algebra.mul (op (Proj.basicOpen ℬ (f : B)))
      (-((m : ℤ) * (d : ℤ))) (-(d : ℤ)) ih (targetDenominatorInverse target f hd)

/-- The literal fraction prescription `a/f^m ↦ s(ψ a) * t^m`. -/
def targetFractionValue (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) {k : ℕ} (a : 𝒜 k) (m : ℕ) :
    (target.algebra.obj ((k : ℤ) + -((m : ℤ) * (d : ℤ)))).val.obj
      (op (Proj.basicOpen ℬ (ψ (f : A)))) :=
  target.algebra.mul (op (Proj.basicOpen ℬ (ψ (f : A)))) (k : ℤ)
    (-((m : ℤ) * (d : ℤ)))
    (targetSection target _ (⟨ψ (a : A), ψ.2 a.2⟩ : ℬ k))
    (targetInversePower target (⟨ψ (f : A), ψ.2 f.2⟩ : ℬ d) hd m)

/-- Extend the degree-`n` prescription to arbitrary fraction representatives by projecting the
numerator to degree `n + m*d`. `Submonoid.log` is the least exponent of the *given* denominator;
its power identity is proved in mathlib. It selects no object from an unproved existence claim.
Negative numerator degrees contribute zero. -/
def targetFractionRepresentative (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (p : A × Submonoid.powers (f : A)) :
    (target.algebra.obj n).val.obj (op (Proj.basicOpen ℬ (ψ (f : A)))) := by
  classical
  let m := Submonoid.log p.2
  let k := n + (m : ℤ) * (d : ℤ)
  exact if h : 0 ≤ k then
    (show (k.toNat : ℤ) + -((m : ℤ) * (d : ℤ)) = n by
      rw [Int.toNat_of_nonneg h]; dsimp [k]; omega) ▸
      targetFractionValue ψ target f hd ((DirectSum.decompose 𝒜 p.1) k.toNat) m
    else 0

/-- The fraction prescription respects the actual localized-module equivalence relation,
including torsion and nilpotent denominators. -/
theorem targetFractionRepresentative_wellDefined
    (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (p q : A × Submonoid.powers (f : A)) (hpq : p ≈ q) :
    targetFractionRepresentative ψ target f hd n p =
      targetFractionRepresentative ψ target f hd n q := sorry

/-- The local comparison on the existing fraction quotient. On the degree-`n` homogeneous
localized module it is the desired comparison; on the full localization it first projects to
that degree. The underlying function is a quotient lift, never a chosen map. -/
def localTargetComparison (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (z : LocalizedModule (Submonoid.powers (f : A)) A) :
    (target.algebra.obj n).val.obj (op (Proj.basicOpen ℬ (ψ (f : A)))) :=
  LocalizedModule.liftOn z (targetFractionRepresentative ψ target f hd n)
    (targetFractionRepresentative_wellDefined ψ target f hd n)

/-- Evaluation on *every* homogeneous representative, without assuming that different powers
of `f` are distinct. In particular this includes `f = 0` and empty standard opens. -/
theorem localTargetComparison_mk (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ) {k : ℕ} (a : 𝒜 k) (m : ℕ)
    (hdeg : (k : ℤ) + -((m : ℤ) * (d : ℤ)) = n) :
    HEq (localTargetComparison ψ target f hd n
      (LocalizedModule.mk (a : A) (Submonoid.pow (f : A) m)))
      (targetFractionValue ψ target f hd a m) := sorry

/-- The local fraction prescription is additive. The permitted targets carry the canonical
Serre algebra and sections; this statement records the additive law of the underlying function. -/
theorem localTargetComparison_add (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (z w : LocalizedModule (Submonoid.powers (f : A)) A) :
    localTargetComparison ψ target f hd n (z + w) =
      localTargetComparison ψ target f hd n z + localTargetComparison ψ target f hd n w := sorry

/- Additive interfaces for the full localization, before restricting to a homogeneous part. -/
theorem localTargetComparison_zero (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ) :
    localTargetComparison ψ target f hd n 0 = 0 := by
  have h := localTargetComparison_add ψ target f hd n 0 0
  simpa using h

theorem localTargetComparison_zsmul (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (r : ℤ) (z : LocalizedModule (Submonoid.powers (f : A)) A) :
    localTargetComparison ψ target f hd n (r • z) =
      r • localTargetComparison ψ target f hd n z := by
  let F : AddMonoidHom (LocalizedModule (Submonoid.powers (f : A)) A)
      ((target.algebra.obj n).val.obj (op (Proj.basicOpen ℬ (ψ (f : A))))) :=
    { toFun := localTargetComparison ψ target f hd n
      map_zero' := localTargetComparison_zero ψ target f hd n
      map_add' := localTargetComparison_add ψ target f hd n }
  exact F.map_zsmul r z

/- The local comparison is an honest ℤ-linear map on the underlying additive modules. -/
def localTargetComparisonLinear (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ) :
    LocalizedModule (Submonoid.powers (f : A)) A →ₗ[ℤ]
      (target.algebra.obj n).val.obj (op (Proj.basicOpen ℬ (ψ (f : A)))) :=
  { toFun := localTargetComparison ψ target f hd n
    map_add' := localTargetComparison_add ψ target f hd n
    map_smul' := localTargetComparison_zsmul ψ target f hd n }

/-- Overlap compatibility: equal fractions after inverting both denominators give equal
sections on every open contained in both target charts. This is the restriction condition
needed for gluing, with equality measured in the existing common localization. -/
theorem localTargetComparison_restrict (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d e : ℕ} (f : 𝒜 d) (g : 𝒜 e) (hd : 0 < d) (he : 0 < e) (n : ℤ)
    (W : (Proj ℬ).Opens)
    (hf : W ≤ Proj.basicOpen ℬ (ψ (f : A)))
    (hg : W ≤ Proj.basicOpen ℬ (ψ (g : A)))
    (z : LocalizedModule (Submonoid.powers (f : A)) A)
    (w : LocalizedModule (Submonoid.powers (g : A)) A)
    (hzw : LocalizedModule.liftOfLE _
        (Submonoid.powers (f : A) ⊔ Submonoid.powers (g : A)) le_sup_left z =
      LocalizedModule.liftOfLE _
        (Submonoid.powers (f : A) ⊔ Submonoid.powers (g : A)) le_sup_right w) :
    ((target.algebra.obj n).val.map (homOfLE hf).op).hom
        (localTargetComparison ψ target f hd n z) =
      ((target.algebra.obj n).val.map (homOfLE hg).op).hom
        (localTargetComparison ψ target g he n w) := sorry

/-- Shifted regular module for an arbitrary graded ring. -/
abbrev serreShift (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) :=
  GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading
    (CanonicalAlgebra.regularModuleGrading 𝒜)) n

/-- The fraction map is a quotient lift of the actual numerator/denominator map. -/
def ringFractionMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x : LocalizedModule P A) : LocalizedModule Q B :=
  LocalizedModule.liftOn x
    (fun p ↦ LocalizedModule.mk (ψ p.1) ⟨ψ (p.2 : A), h p.2⟩) (by
      intro p q hpq
      obtain ⟨s, hs⟩ := hpq
      apply LocalizedModule.mk_eq.mpr
      refine ⟨⟨ψ (s : A), h s⟩, ?_⟩
      change ψ (s : A) * (ψ (q.2 : A) * ψ p.1) =
        ψ (s : A) * (ψ (p.2 : A) * ψ q.1)
      simpa only [Submonoid.smul_def, smul_eq_mul, map_mul] using congrArg ψ hs)

/-- On representatives this is precisely a/s ↦ ψ(a)/ψ(s). -/
theorem ringFractionMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (s : P) :
    ringFractionMap ψ P Q h (LocalizedModule.mk a s) =
      LocalizedModule.mk (ψ a) ⟨ψ (s : A), h s⟩ :=
  LocalizedModule.liftOn_mk _ _ _

/-- The fraction map preserves zero. -/
@[simp] theorem ringFractionMap_zero (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) :
    ringFractionMap ψ P Q h 0 = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P), ringFractionMap_mk, map_zero,
    LocalizedModule.zero_mk]

/-- The fraction map preserves addition, including the common-denominator relation. -/
theorem ringFractionMap_add (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x y : LocalizedModule P A) :
    ringFractionMap ψ P Q h (x + y) =
      ringFractionMap ψ P Q h x + ringFractionMap ψ P Q h y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    simp only [LocalizedModule.mk_add_mk, ringFractionMap_mk,
      Submonoid.smul_def, smul_eq_mul, map_add, map_mul, Submonoid.coe_mul]
    congr 1

/-- The numerator map is semilinear for the original graded ring map. -/
theorem ringFractionMap_smul (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (x : LocalizedModule P A) :
    ringFractionMap ψ P Q h (a • x) =
      ψ a • ringFractionMap ψ P Q h x := by
  induction x using LocalizedModule.induction_on with
  | h b s =>
    simp only [LocalizedModule.smul'_mk, ringFractionMap_mk, smul_eq_mul, map_mul]

/-- Enlarging the source and target denominator sets commutes with the fraction map. -/
theorem ringFractionMap_liftOfLE (ψ : 𝒜 →+*ᵍ ℬ)
    (P P' : Submonoid A) (Q Q' : Submonoid B) (hP : P ≤ P') (hQ : Q ≤ Q')
    (h : ∀ s : P, ψ (s : A) ∈ Q) (h' : ∀ s : P', ψ (s : A) ∈ Q')
    (x : LocalizedModule P A) :
    ringFractionMap ψ P' Q' h' (LocalizedModule.liftOfLE P P' hP x) =
      LocalizedModule.liftOfLE Q Q' hQ (ringFractionMap ψ P Q h x) := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    have hsource : LocalizedModule.liftOfLE P P' hP (LocalizedModule.mk a s) =
        LocalizedModule.mk a ⟨(s : A), hP s.property⟩ := by
      simpa only [← IsLocalizedModule.mk_eq_mk'] using
        IsLocalizedModule.liftOfLE_mk' P P' hP
          (LocalizedModule.mkLinearMap P A) (LocalizedModule.mkLinearMap P' A) a s
    rw [hsource, ringFractionMap_mk, ringFractionMap_mk]
    simpa only [← IsLocalizedModule.mk_eq_mk'] using
      (IsLocalizedModule.liftOfLE_mk' Q Q' hQ
        (LocalizedModule.mkLinearMap Q B) (LocalizedModule.mkLinearMap Q' B)
        (ψ a) ⟨ψ (s : A), h s⟩).symm

/-- A graded ring map preserves the shifted degree-zero homogeneous part. -/
theorem ringFractionMap_mem (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ)
    (x : localization 𝒜 (serreShift 𝒜 n) P) :
    ringFractionMap ψ P Q h x ∈ localization ℬ (serreShift ℬ n) Q := by
  obtain ⟨i, a, s, hs, hx⟩ := x.property
  have map_shift (b : A) (hb : b ∈ serreShift 𝒜 n (i : ℤ)) :
      ψ b ∈ serreShift ℬ n (i : ℤ) := by
    simp only [serreShift, GradedModule.shiftGrading,
      Equiv.addRight_symm_apply, neg_neg] at hb ⊢
    unfold DirectSum.Decomposition.natToIntGrading at hb ⊢
    by_cases hi : 0 ≤ (i : ℤ) + n
    · simp only [if_pos hi] at hb ⊢
      exact ψ.map_mem hb
    · simp only [if_neg hi, Submodule.mem_bot] at hb ⊢
      rw [hb, map_zero]
  have ha := map_shift (a : A) a.property
  refine ⟨i, ⟨ψ (a : A), ha⟩, ⟨ψ (s : A), ψ.map_mem s.2⟩, h ⟨(s : A), hs⟩, ?_⟩
  rw [hx]
  exact ringFractionMap_mk ψ P Q h (a : A) ⟨(s : A), hs⟩

/-- The induced map of the actual homogeneous localized modules. -/
def ringLocalizedTwistMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ) :
    localization 𝒜 (serreShift 𝒜 n) P → localization ℬ (serreShift ℬ n) Q :=
  fun x ↦ ⟨ringFractionMap ψ P Q h x, ringFractionMap_mem ψ P Q h n x⟩


/-- Compatibility with the degree-zero localized structure rings. -/
theorem ringLocalizedTwistMap_smul (ψ : 𝒜 →+*ᵍ ℬ)
    (P : Submonoid A) (Q : Submonoid B) (h : P ≤ Q.comap ψ)
    (n : ℤ) (r : HomogeneousLocalization 𝒜 P)
    (z : localization 𝒜 (serreShift 𝒜 n) P) :
    ringLocalizedTwistMap ψ P Q (fun t => h t.2) n (r • z) =
      (HomogeneousLocalization.map ψ h r) •
        ringLocalizedTwistMap ψ P Q (fun t => h t.2) n z := sorry

/-- The comparison of homogeneous localized modules is semilinear over the actual
map of degree-zero structure rings, rather than only linear over the integers. -/
def ringLocalizedTwistLinear (ψ : 𝒜 →+*ᵍ ℬ)
    (P : Submonoid A) (Q : Submonoid B) (h : P ≤ Q.comap ψ) (n : ℤ) :
    localization 𝒜 (serreShift 𝒜 n) P →ₛₗ[HomogeneousLocalization.map ψ h]
      localization ℬ (serreShift ℬ n) Q where
  toFun := ringLocalizedTwistMap ψ P Q (fun t => h t.2) n
  map_add' := fun x y => Subtype.ext (ringFractionMap_add ψ P Q (fun t => h t.2) x.1 y.1)
  map_smul' := ringLocalizedTwistMap_smul ψ P Q h n

/-- ψ sends powers of a given denominator to powers of its image, even if it is nilpotent. -/
theorem powers_image_le (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    Submonoid.powers f ≤ (Submonoid.powers (ψ f)).comap ψ := by
  intro a ha
  obtain ⟨m, rfl⟩ := ha
  exact ⟨m, (map_pow ψ f m).symm⟩

/-- The chart comparison (A_f)_n → (B_ψf)_n along A_(f) → B_(ψf). -/
def chartTwistSemilinear (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (f : 𝒜 d) (n : ℤ) :=
  ringLocalizedTwistLinear ψ (Submonoid.powers (f : A))
    (Submonoid.powers (ψ (f : A))) (powers_image_le ψ (f : A)) n

/-- Denominators outside the inverse-image prime remain outside the target prime. -/
theorem target_maps_primeCompl (ψ : 𝒜 →+*ᵍ ℬ) (x : (projMapDomain ψ).toScheme) :
    ∀ s : ((projMapMap ψ) x).asHomogeneousIdeal.toIdeal.primeCompl,
      ψ (s : A) ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl := sorry

/-- The open of the ambient target on which inverse-image sections are evaluated. -/
def targetImageOpen (ψ : 𝒜 →+*ᵍ ℬ) (U : (Proj 𝒜).Opens) : (Proj ℬ).Opens :=
  (projMapDomain ψ).ι ''ᵁ (projMapMap ψ ⁻¹ᵁ U)

/-- Apply the homogeneous-fraction map pointwise on the genuine partial domain. -/
def serrePointFamily (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : sections 𝒜 (serreShift 𝒜 n) U) :
    PointFamily ℬ (serreShift ℬ n) (targetImageOpen ψ U) :=
  fun x ↦
    let y : (projMapDomain ψ).toScheme :=
      ⟨x.1, (projMapDomain ψ).ι_image_le _ x.2⟩
    ringLocalizedTwistMap ψ (((projMapMap ψ) y).asHomogeneousIdeal.toIdeal.primeCompl)
      x.1.asHomogeneousIdeal.toIdeal.primeCompl (target_maps_primeCompl ψ y) n
      (s.1 ⟨projMapMap ψ y,
        ((projMapDomain ψ).mem_ι_image_iff (x := y)
          (V := projMapMap ψ ⁻¹ᵁ U)).mp x.2⟩)

/-- Fraction-induced point families are locally represented by homogeneous fractions. -/
theorem serrePointFamily_isLocallyRepresentable (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (Proj 𝒜).Opens) (s : sections 𝒜 (serreShift 𝒜 n) U) :
    IsLocallyRepresentable ℬ (serreShift ℬ n) (targetImageOpen ψ U)
      (serrePointFamily ψ n U s) := sorry

/-- The section map on the image open sends each fraction to its image fraction. -/
def serreSectionMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj (op U)) :
    (CanonicalAlgebra.twistOfGradedRing ℬ n).val.obj (op (targetImageOpen ψ U)) :=
  ⟨serrePointFamily ψ n U s, serrePointFamily_isLocallyRepresentable ψ n U s⟩

/-- The section maps are additive and linear for the direct-image scalar action. -/
theorem serreDirectImageApp_laws (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens) :
    (∀ s t, serreSectionMap ψ n U (s + t) =
      serreSectionMap ψ n U s + serreSectionMap ψ n U t) ∧
    (let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj (op U)
    ∀ (r : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) s,
      serreSectionMap ψ n U (r • s) =
        @SMul.smul _ N N.isModule.toSMul r (serreSectionMap ψ n U s)) := sorry

/-- Linearize the actual fraction map with the direct-image module structures. -/
def serreDirectImageApp (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ) :
    (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj U ⟶
      ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj U :=
  let M := (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj U
  let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
    ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj U
  @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
    M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
    { toFun := serreSectionMap ψ n U.unop
      map_add' := (serreDirectImageApp_laws ψ n U.unop).1
      map_smul' := (serreDirectImageApp_laws ψ n U.unop).2 }

/-- Fraction maps commute with restriction of sections. -/
theorem serreDirectImageHom_naturality (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    {U V : ((Proj 𝒜).Opens)ᵒᵖ} (i : U ⟶ V) :
    (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.map i ≫
      (ModuleCat.restrictScalars ((Proj 𝒜).ringCatSheaf.obj.map i).hom).map
        (serreDirectImageApp ψ n V) =
      serreDirectImageApp ψ n U ≫
        ((Scheme.Modules.pushforward (projMapMap ψ)).obj
          ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.map i := sorry

/-- The sheaf morphism to direct image is assembled from homogeneous-fraction maps. -/
def serreDirectImageHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    CanonicalAlgebra.twistOfGradedRing 𝒜 n ⟶ (Scheme.Modules.pushforward (projMapMap ψ)).obj
      ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι) where
  val :=
    { app := serreDirectImageApp ψ n
      naturality := fun {_ _} i ↦ serreDirectImageHom_naturality ψ n i }

/-- The integral Serre comparison on the natural domain is adjoint to the fraction map. -/
def serrePartialHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (projMapMap ψ)).obj (CanonicalAlgebra.twistOfGradedRing 𝒜 n) ⟶
      (Scheme.Modules.pullback (projMapDomain ψ).ι).obj (CanonicalAlgebra.twistOfGradedRing ℬ n) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (projMapMap ψ)).homEquiv _ _).symm
      (serreDirectImageHom ψ n) ≫
    (Scheme.Modules.restrictFunctorIsoPullback (projMapDomain ψ).ι).hom.app
      (CanonicalAlgebra.twistOfGradedRing ℬ n)



/-- The specified target is the actual Serre twist, transported by its defining equality. -/
def targetSerreIso (target : ProjTwistAlgebra ℬ) (n : ℤ) :
    CanonicalAlgebra.twistOfGradedRing ℬ n ≅ target.algebra.obj n :=
  eqToIso ((congrArg (fun C => C.obj n) target.algebra_eq_serre).trans
    (CanonicalAlgebra.algebraOfGradedRing_obj ℬ n)).symm

/-- The genuine comparison of structure-sheaf modules on the natural domain.
The underlying canonical map applies ψ to numerators and denominators at each point;
the final transport uses the target's specified Serre equality. -/
def targetPartialHom (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (projMapMap ψ)).obj
        (CanonicalAlgebra.twistOfGradedRing 𝒜 n) ⟶
      (Scheme.Modules.pullback (projMapDomain ψ).ι).obj (target.algebra.obj n) :=
  serrePartialHom ψ n ≫
    (Scheme.Modules.pullback (projMapDomain ψ).ι).map (targetSerreIso target n).hom

/-- The global comparison on sections before adjunction is the explicitly assembled
pointwise fraction map. This exposes its restriction-compatible construction. -/
theorem serreDirectImageHom_apply (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (Proj 𝒜).Opens)
    (s : (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj (op U)) :
    ((serreDirectImageHom ψ n).val.app (op U)).hom s = serreSectionMap ψ n U s := rfl

/-- On a standard chart the global comparison is the original target fraction prescription.
The source section is specified by its actual homogeneous-localization values, so the statement
neither chooses a representative nor assumes a standard open is nonempty. -/
theorem targetPartialHom_chart (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (z : away 𝒜 (serreShift 𝒜 n) f)
    (s : (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj
      (op (Proj.basicOpen 𝒜 (f : A))))
    (hs : ∀ x : Proj.basicOpen 𝒜 (f : A), s.1 x =
      awayToPoint 𝒜 (serreShift 𝒜 n) f x z) :
    HEq (((targetSerreIso target n).hom.val.app
        (op (targetImageOpen ψ (Proj.basicOpen 𝒜 (f : A))))).hom
      (serreSectionMap ψ n _ s))
      (localTargetComparison ψ target f hd n z.1) := sorry

end LocalTarget

end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
