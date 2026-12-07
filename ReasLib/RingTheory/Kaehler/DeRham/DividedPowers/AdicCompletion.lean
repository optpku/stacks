module

public import ReasLib.RingTheory.DividedPowers.PrincipalCompletion
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem.Limits
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Map
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.QuotientSystem
import Mathlib.CategoryTheory.Filtered.Final

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DividedPowerDifferential

variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) {J : Ideal B} (δ : DividedPowers J) (p : ℕ)
variable (h_nilpotent : IsNilpotent (p : B ⧸ J))

/-- The positive index shifted by the stable principal-power offset. -/
noncomputable def offsetIndex (e : ℕ+) : ℕ+ :=
  ⟨(e : ℕ) + DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent,
    Nat.add_pos_left e.pos _⟩

/-- The stable quotient ring with its induced divided powers. -/
noncomputable abbrev stableStageRing (e : ℕ+) : DividedPowerRing :=
  DividedPowers.QuotientPowerTower.stage δ (Ideal.span {(p : B)})
    (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)
    (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent) (e : ℕ)

/-- The Kähler module for the specified ring homomorphism. -/
noncomputable abbrev originalKaehlerModule : ModuleCat.{u} B :=
  -- Local instance justification (noncanonical choice): the Kähler module depends on the explicit base map f rather than an ambient algebra.
  letI : Algebra A B := f.toAlgebra
  ModuleCat.of B (KaehlerDifferential A B)

/-- The Kähler module of a stable quotient, restricted along its quotient map. -/
noncomputable abbrev stableKaehlerStage (e : ℕ+) : ModuleCat.{u} B :=
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  -- Local instance justification (noncanonical choice): the relative Kähler module uses the composite of f and this quotient map.
  letI : Algebra A S := (q.comp f).toAlgebra
  (ModuleCat.restrictScalars q).obj (ModuleCat.of S (KaehlerDifferential A S))

/-- The relative divided-power differential of a stable quotient, restricted to the original ring. -/
noncomputable abbrev stableStage (e : ℕ+) : ModuleCat.{u} B :=
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  -- Local instance justification (noncanonical choice): the relative divided-power differential uses the composite base map q.comp f.
  letI : Algebra A S := (q.comp f).toAlgebra
  (ModuleCat.restrictScalars q).obj
    (ModuleCat.of S (KaehlerDifferential.DeRham.dividedPowerDifferential (q.comp f) S.dividedPowers))

/-- The quotient-factor transition between stable quotient rings. -/
noncomputable def stableStageRingHom {i j : ℕ+} (hij : j ≤ i) :
    stableStageRing δ p h_nilpotent i →+* stableStageRing δ p h_nilpotent j :=
  Ideal.Quotient.factor <| Ideal.pow_le_pow_right <|
    Nat.add_le_add_right hij (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)

/-- The Kähler map of a stable quotient transition with its restricted scalar actions. -/
noncomputable def stableStageKaehlerMap {i j : ℕ+} (hij : j ≤ i) :
    stableKaehlerStage f δ p h_nilpotent i →ₗ[B] stableKaehlerStage f δ p h_nilpotent j :=
  let restrictionMap
      (base source target : Type u) [CommRing base] [CommRing source] [CommRing target]
      [Algebra base source] [Algebra base target] [Algebra source target]
      [IsScalarTower base source target] :
      ModuleCat.of source (KaehlerDifferential base source) ⟶
        (ModuleCat.restrictScalars (algebraMap source target)).obj
          (ModuleCat.of target (KaehlerDifferential base target)) :=
    let native := KaehlerDifferential.map base base source target
    ModuleCat.ofHom (X := ModuleCat.of source (KaehlerDifferential base source))
      (Y := (ModuleCat.restrictScalars (algebraMap source target)).obj
        (ModuleCat.of target (KaehlerDifferential base target)))
      { toFun := native
        map_add' := native.map_add
        map_smul' := fun scalar differential ↦ (native.map_smul scalar differential).trans
          (IsScalarTower.algebraMap_smul target scalar (native differential)).symm }
  let Si := stableStageRing δ p h_nilpotent i
  let Sj := stableStageRing δ p h_nilpotent j
  let qi : B →+* Si := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
  let qj : B →+* Sj := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
  let φ := stableStageRingHom δ p h_nilpotent hij
  let inclusion : Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ) ≤
      Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ) :=
    Ideal.pow_le_pow_right (Nat.add_le_add_right hij
      (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent))
  -- Local instance justification (noncanonical choice): both Kähler modules depend on the specified quotient composites of f.
  letI : Algebra A Si := (qi.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): the target base action is the specified quotient composite of f.
  letI : Algebra A Sj := (qj.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): the transition algebra is induced by the explicit quotient-factor map.
  letI : Algebra Si Sj := φ.toAlgebra
  -- Local instance justification (defeq pin): quotient-factor compatibility supplies the canonical tower for the Kähler map.
  letI : IsScalarTower A Si Sj := IsScalarTower.of_algebraMap_eq
    (fun scalar ↦ (Ideal.Quotient.factor_mk inclusion (f scalar)).symm)
  let target := ModuleCat.of Sj (KaehlerDifferential A Sj)
  ((ModuleCat.restrictScalars qi).map (restrictionMap A Si Sj) ≫
    (ModuleCat.restrictScalarsComp'App qi φ qj (Ideal.Quotient.factor_comp_mk inclusion).symm target).inv).hom

/-- Stable quotient transitions carry divided-power relations into divided-power relations. -/
theorem stableStageKaehlerMap_relations {i j : ℕ+} (hij : j ≤ i) :
    let Si := stableStageRing δ p h_nilpotent i
    let Sj := stableStageRing δ p h_nilpotent j
    let qi : B →+* Si := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
    let qj : B →+* Sj := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
    -- Local instance justification (noncanonical choice): the relation submodule uses the explicit composite base map.
    letI : Algebra A Si := (qi.comp f).toAlgebra
    -- Local instance justification (noncanonical choice): the target relation submodule uses the explicit composite base map.
    letI : Algebra A Sj := (qj.comp f).toAlgebra
    -- Local instance justification (noncanonical choice): relation restriction follows the specified source quotient homomorphism.
    letI : Algebra B Si := qi.toAlgebra
    -- Local instance justification (noncanonical choice): relation restriction follows the specified target quotient homomorphism.
    letI : Algebra B Sj := qj.toAlgebra
    -- Local instance justification (defeq pin): relation restriction uses the source B-action stored in stableKaehlerStage.
    letI : Module B (KaehlerDifferential A Si) := (stableKaehlerStage f δ p h_nilpotent i).isModule
    -- Local instance justification (defeq pin): relation restriction uses the target B-action stored in stableKaehlerStage.
    letI : Module B (KaehlerDifferential A Sj) := (stableKaehlerStage f δ p h_nilpotent j).isModule
    -- Local instance justification (defeq pin): source relation restriction needs the scalar tower of its stored compHom action.
    letI : IsScalarTower B Si (KaehlerDifferential A Si) := IsScalarTower.of_compHom B Si (KaehlerDifferential A Si)
    -- Local instance justification (defeq pin): target relation restriction needs the scalar tower of its stored compHom action.
    letI : IsScalarTower B Sj (KaehlerDifferential A Sj) := IsScalarTower.of_compHom B Sj (KaehlerDifferential A Sj)
    (KaehlerDifferential.DeRham.dividedPowerRelations (qi.comp f) Si.dividedPowers).restrictScalars B ≤
      ((KaehlerDifferential.DeRham.dividedPowerRelations (qj.comp f) Sj.dividedPowers).restrictScalars B).comap
        (stableStageKaehlerMap f δ p h_nilpotent hij) := by
  let Si := stableStageRing δ p h_nilpotent i
  let Sj := stableStageRing δ p h_nilpotent j
  let qi : B →+* Si := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
  let qj : B →+* Sj := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
  let φ : Si →+* Sj := stableStageRingHom δ p h_nilpotent hij
  letI : Algebra A Si := (qi.comp f).toAlgebra
  letI : Algebra A Sj := (qj.comp f).toAlgebra
  letI : Algebra B Si := qi.toAlgebra
  letI : Algebra B Sj := qj.toAlgebra
  letI : Algebra Si Sj := φ.toAlgebra
  letI : IsScalarTower A Si Sj := IsScalarTower.of_algebraMap_eq
    (fun scalar ↦ (Ideal.Quotient.factor_mk
      (Ideal.pow_le_pow_right (Nat.add_le_add_right hij
        (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)))
      (f scalar)).symm)
  let hDP : DividedPowers.IsDPMorphism Si.dividedPowers Sj.dividedPowers φ := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨?_, ?_⟩
    · change Ideal.map φ (J.map qi) ≤ J.map qj
      rw [Ideal.map_map]
      apply le_of_eq
      congr 1
    · intro n hn a ha
      obtain ⟨x, hx, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective qi Ideal.Quotient.mk_surjective).mp ha
      change Sj.dividedPowers.dpow n (φ (qi x)) =
        φ (Si.dividedPowers.dpow n (qi x))
      have hφ (y : B) : φ (qi y) = qj y := by
        change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ y) = _
        rw [Ideal.Quotient.factor_mk]
        rfl
      have hdpj : Sj.dividedPowers.dpow n (qj x) = qj (δ.dpow n x) := by
        change (DividedPowers.Quotient.dividedPowers δ
          (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent
            (j : ℕ))).dpow n
          (Ideal.Quotient.mk (_ ^ ((j : ℕ) +
            DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)) x) = _
        exact DividedPowers.Quotient.dpow_apply δ
          (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent
            (j : ℕ)) hx
      have hdpi : Si.dividedPowers.dpow n (qi x) = qi (δ.dpow n x) := by
        change (DividedPowers.Quotient.dividedPowers δ
          (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent
            (i : ℕ))).dpow n
          (Ideal.Quotient.mk (_ ^ ((i : ℕ) +
            DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)) x) = _
        exact DividedPowers.Quotient.dpow_apply δ
          (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent
            (i : ℕ)) hx
      calc
        Sj.dividedPowers.dpow n (φ (qi x)) = qj (δ.dpow n x) := by rw [hφ x, hdpj]
        _ = φ (qi (δ.dpow n x)) := (hφ (δ.dpow n x)).symm
        _ = φ (Si.dividedPowers.dpow n (qi x)) := by rw [hdpi]
  have h := CrystallinePDDeRham.kaehlerMap_relations A Si Sj
    Si.dividedPowers Sj.dividedPowers hDP
  exact h

/-- The induced transition on divided-power differential quotient modules. -/
noncomputable def stableStageMap {i j : ℕ+} (hij : j ≤ i) :
    stableStage f δ p h_nilpotent i ⟶ stableStage f δ p h_nilpotent j :=
  let Si := stableStageRing δ p h_nilpotent i
  let Sj := stableStageRing δ p h_nilpotent j
  let qi : B →+* Si := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
  let qj : B →+* Sj := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
  -- Local instance justification (noncanonical choice): quotient descent uses the explicitly specified base map at the source.
  letI : Algebra A Si := (qi.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): quotient descent uses the explicitly specified base map at the target.
  letI : Algebra A Sj := (qj.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): scalar restriction uses the specified source quotient map.
  letI : Algebra B Si := qi.toAlgebra
  -- Local instance justification (noncanonical choice): scalar restriction uses the specified target quotient map.
  letI : Algebra B Sj := qj.toAlgebra
  -- Local instance justification (defeq pin): quotient descent uses the source action of the bundled restricted Kähler module.
  letI : Module B (KaehlerDifferential A Si) := (stableKaehlerStage f δ p h_nilpotent i).isModule
  -- Local instance justification (defeq pin): quotient descent uses the target action of the bundled restricted Kähler module.
  letI : Module B (KaehlerDifferential A Sj) := (stableKaehlerStage f δ p h_nilpotent j).isModule
  -- Local instance justification (defeq pin): the source quotient-restriction equivalence needs the canonical compHom tower.
  letI : IsScalarTower B Si (KaehlerDifferential A Si) := IsScalarTower.of_compHom B _ _
  -- Local instance justification (defeq pin): the target quotient-restriction equivalence needs the canonical compHom tower.
  letI : IsScalarTower B Sj (KaehlerDifferential A Sj) := IsScalarTower.of_compHom B _ _
  let sourceRelations := KaehlerDifferential.DeRham.dividedPowerRelations (qi.comp f) Si.dividedPowers
  let targetRelations := KaehlerDifferential.DeRham.dividedPowerRelations (qj.comp f) Sj.dividedPowers
  ModuleCat.ofHom <| (Submodule.Quotient.restrictScalarsEquiv B targetRelations).toLinearMap ∘ₗ
    (sourceRelations.restrictScalars B).mapQ (targetRelations.restrictScalars B)
      (stableStageKaehlerMap f δ p h_nilpotent hij)
      (stableStageKaehlerMap_relations f δ p h_nilpotent hij) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv B sourceRelations).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem stableStage_hom_ext (e : ℕ+) {M : ModuleCat.{u} B}
    (g h : stableStage f δ p h_nilpotent e ⟶ M)
    (hD :
      let S := stableStageRing δ p h_nilpotent e
      let q : B →+* S := Ideal.Quotient.mk
        (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
      letI : Algebra A S := (q.comp f).toAlgebra
      ∀ b : B, g (Submodule.Quotient.mk (KaehlerDifferential.D A S (q b))) =
        h (Submodule.Quotient.mk (KaehlerDifferential.D A S (q b)))) : g = h := by
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  letI : Algebra A S := (q.comp f).toAlgebra
  letI : Algebra B S := q.toAlgebra
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    have hx : x ∈ Submodule.span S (Set.range (KaehlerDifferential.D A S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective q) s
      exact hD b
    | zero => exact g.hom.map_zero.trans h.hom.map_zero.symm
    | add x y _ _ hx hy =>
      change g.hom (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
        h.hom (Submodule.Quotient.mk x + Submodule.Quotient.mk y)
      rw [g.hom.map_add, h.hom.map_add, hx, hy]
    | smul s x _ hx =>
      obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective q) s
      change g.hom (b • Submodule.Quotient.mk x) = h.hom (b • Submodule.Quotient.mk x)
      rw [g.hom.map_smul, h.hom.map_smul, hx]

set_option backward.isDefEq.respectTransparency false in
/-- Stable transitions send the differential of an original coefficient to its target differential. -/
theorem stableStageMap_differential {i j : ℕ+} (hij : j ≤ i) (b : B) :
    let Si := stableStageRing δ p h_nilpotent i
    let Sj := stableStageRing δ p h_nilpotent j
    let qi : B →+* Si := Ideal.Quotient.mk
      (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
    let qj : B →+* Sj := Ideal.Quotient.mk
      (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
    letI : Algebra A Si := (qi.comp f).toAlgebra
    letI : Algebra A Sj := (qj.comp f).toAlgebra
    stableStageMap f δ p h_nilpotent hij
        (Submodule.Quotient.mk (KaehlerDifferential.D A Si (qi b))) =
      Submodule.Quotient.mk (KaehlerDifferential.D A Sj (qj b)) := by
  let Si := stableStageRing δ p h_nilpotent i
  let Sj := stableStageRing δ p h_nilpotent j
  let qi : B →+* Si := Ideal.Quotient.mk
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
  let qj : B →+* Sj := Ideal.Quotient.mk
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
  letI : Algebra A Si := (qi.comp f).toAlgebra
  letI : Algebra A Sj := (qj.comp f).toAlgebra
  letI : Algebra Si Sj := (stableStageRingHom δ p h_nilpotent hij).toAlgebra
  letI : IsScalarTower A Si Sj := IsScalarTower.of_algebraMap_eq
    (fun a => (Ideal.Quotient.factor_mk
      (Ideal.pow_le_pow_right (Nat.add_le_add_right hij
        (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent))) (f a)).symm)
  letI : Algebra B Si := qi.toAlgebra
  letI : Algebra B Sj := qj.toAlgebra
  letI : Module B (KaehlerDifferential A Si) := (stableKaehlerStage f δ p h_nilpotent i).isModule
  letI : Module B (KaehlerDifferential A Sj) := (stableKaehlerStage f δ p h_nilpotent j).isModule
  letI : IsScalarTower B Si (KaehlerDifferential A Si) := IsScalarTower.of_compHom B Si _
  letI : IsScalarTower B Sj (KaehlerDifferential A Sj) := IsScalarTower.of_compHom B Sj _
  change Submodule.Quotient.mk
      (KaehlerDifferential.map A A Si Sj (KaehlerDifferential.D A Si (qi b))) =
    Submodule.Quotient.mk (KaehlerDifferential.D A Sj (qj b))
  rw [KaehlerDifferential.map_D]
  rfl

/-- A stable differential transition at an unchanged index is the identity. -/
theorem stableStageMap_id (e : ℕ+) :
    stableStageMap f δ p h_nilpotent (le_refl e) = 𝟙 (stableStage f δ p h_nilpotent e) := by
  apply stableStage_hom_ext f δ p h_nilpotent e
  dsimp only
  intro b
  exact stableStageMap_differential f δ p h_nilpotent (le_refl e) b

/-- Stable differential transitions compose along inequalities of indices. -/
theorem stableStageMap_comp {i j k : ℕ+} (hij : j ≤ i) (hjk : k ≤ j) :
    stableStageMap f δ p h_nilpotent (hjk.trans hij) =
      stableStageMap f δ p h_nilpotent hij ≫ stableStageMap f δ p h_nilpotent hjk := by
  apply stableStage_hom_ext f δ p h_nilpotent i
  dsimp only
  intro b
  rw [ModuleCat.comp_apply, stableStageMap_differential,
    stableStageMap_differential, stableStageMap_differential]

/-- The inverse system of stable quotient divided-power differential modules. -/
noncomputable def stableSystem : PNatInverseSystem (ModuleCat.{u} B) where
  obj index := stableStage f δ p h_nilpotent (OrderDual.ofDual index)
  map transition := stableStageMap f δ p h_nilpotent (leOfHom transition)
  map_id index := stableStageMap_id f δ p h_nilpotent (OrderDual.ofDual index)
  map_comp first second := stableStageMap_comp f δ p h_nilpotent (leOfHom first) (leOfHom second)

/-- The stage of the stable inverse system is its specified differential module. -/
theorem stableSystem_stage (e : ℕ+) :
    (stableSystem f δ p h_nilpotent).stage e = stableStage f δ p h_nilpotent e := rfl

/-- The principal-adic completion with divided powers on the kernel of its quotient map. -/
noncomputable abbrev completedRing : DividedPowerRing :=
  let offset := DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent
  let hpow := DividedPowers.PrincipalCompletion.stableOffset_pow_le δ p h_nilpotent
  DividedPowers.QuotientPowerTower.completion (Ideal.span {(p : B)}) offset hpow
    (DividedPowers.PrincipalCompletion.powers δ p offset hpow)

/-- The completed relative Kähler module, restricted to the original ring. -/
noncomputable abbrev completedKaehlerModule : ModuleCat.{u} B :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let q : B →+* R := algebraMap B R
  -- Local instance justification (noncanonical choice): the completion's base algebra is the composite of f with the completion homomorphism.
  letI : Algebra A R := (q.comp f).toAlgebra
  (ModuleCat.restrictScalars q).obj (ModuleCat.of R (KaehlerDifferential A R))

/-- The relative divided-power differential module of the completed ring. -/
noncomputable abbrev completedDifferential : Type u :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  KaehlerDifferential.DeRham.dividedPowerDifferential ((algebraMap B R).comp f)
    (completedRing δ p h_nilpotent).dividedPowers

/-- The completed divided-power differential module with its restricted original-ring action. -/
noncomputable abbrev completedModule : ModuleCat.{u} B :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  -- Local instance justification (noncanonical choice): the completed differential is relative to the prescribed composite of f.
  letI : Algebra A R := ((algebraMap B R).comp f).toAlgebra
  (ModuleCat.restrictScalars (algebraMap B R)).obj
    (ModuleCat.of R (completedDifferential f δ p h_nilpotent))

/-- The positive principal-power quotient system of the completed differential, restricted to the original ring. -/
noncomputable def completedSystem : PNatInverseSystem (ModuleCat.{u} B) :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  -- Local instance justification (noncanonical choice): the coefficient-ring quotient system uses the completed differential for the explicit base map f.
  letI : Algebra A R := ((algebraMap B R).comp f).toAlgebra
  AdicCompletion.positiveQuotientSystem (Ideal.span {(p : R)})
    (completedDifferential f δ p h_nilpotent) ⋙ ModuleCat.restrictScalars (algebraMap B R)

/-- The positive principal-power quotient system of the original divided-power differential. -/
noncomputable abbrev originalSystem : PNatInverseSystem (ModuleCat.{u} B) :=
  -- Local instance justification (noncanonical choice): the original differential depends on the explicitly specified base map f.
  letI : Algebra A B := f.toAlgebra
  AdicCompletion.positiveQuotientSystem (Ideal.span {(p : B)})
    (KaehlerDifferential.DeRham.dividedPowerDifferential f δ)

/-- The Kähler map induced by the quotient to a stable stage. -/
noncomputable def originalStageKaehlerMap (e : ℕ+) :
    originalKaehlerModule f →ₗ[B] stableKaehlerStage f δ p h_nilpotent e :=
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  -- Local instance justification (noncanonical choice): the original Kähler module is relative to the explicit base map f.
  letI : Algebra A B := f.toAlgebra
  -- Local instance justification (noncanonical choice): the target Kähler module is relative to the composite quotient base map.
  letI : Algebra A S := (q.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): the quotient induces the scalar action used by the differential map.
  letI : Algebra B S := q.toAlgebra
  -- Local instance justification (defeq pin): the composite quotient algebra has the canonical scalar tower needed by KaehlerDifferential.map.
  letI : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  -- Local instance justification (defeq pin): the codomain action is the one stored in stableKaehlerStage.
  letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
  -- Local instance justification (defeq pin): the bundled restricted action is compatible with the quotient-ring action.
  letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B _ _
  KaehlerDifferential.map A A B S

/-- The quotient Kähler map preserves the divided-power relation submodules. -/
theorem originalStageKaehlerMap_relations (e : ℕ+) :
    let S := stableStageRing δ p h_nilpotent e
    let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
    -- Local instance justification (noncanonical choice): original relations are formed relative to the explicit base map f.
    letI : Algebra A B := f.toAlgebra
    -- Local instance justification (noncanonical choice): quotient relations are formed relative to the composite base map.
    letI : Algebra A S := (q.comp f).toAlgebra
    -- Local instance justification (noncanonical choice): relation restriction follows the specified quotient homomorphism.
    letI : Algebra B S := q.toAlgebra
    -- Local instance justification (defeq pin): the restricted relation submodule carries the action stored in stableKaehlerStage.
    letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
    -- Local instance justification (defeq pin): relation restriction needs the scalar tower of its stored compHom action.
    letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B S (KaehlerDifferential A S)
    KaehlerDifferential.DeRham.dividedPowerRelations f δ ≤
      ((KaehlerDifferential.DeRham.dividedPowerRelations (q.comp f) S.dividedPowers).restrictScalars B).comap
        (originalStageKaehlerMap f δ p h_nilpotent e) := by
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  letI : Algebra A B := f.toAlgebra
  letI : Algebra A S := (q.comp f).toAlgebra
  letI : Algebra B S := q.toAlgebra
  letI : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
  letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B S _
  apply Submodule.span_le.mpr
  rintro _ ⟨n, x, hx, hn, rfl⟩
  change KaehlerDifferential.map A A B S
      (KaehlerDifferential.D A B (δ.dpow n x) -
        δ.dpow (n - 1) x • KaehlerDifferential.D A B x) ∈
    KaehlerDifferential.DeRham.dividedPowerRelations (q.comp f) S.dividedPowers
  rw [map_sub, map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
  change KaehlerDifferential.D A S (q (δ.dpow n x)) -
      q (δ.dpow (n - 1) x) • KaehlerDifferential.D A S (q x) ∈
    KaehlerDifferential.DeRham.dividedPowerRelations (q.comp f) S.dividedPowers
  have hδ (k : ℕ) : q (δ.dpow k x) = S.dividedPowers.dpow k (q x) :=
    (DividedPowers.Quotient.dpow_apply δ
      (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent (e : ℕ)) hx).symm
  rw [hδ n, hδ (n - 1)]
  exact Submodule.subset_span ⟨n, q x, Ideal.mem_map_of_mem q hx, hn, rfl⟩

/-- The original divided-power differential map to a stable quotient differential. -/
noncomputable def originalStageLinearMap (e : ℕ+) :
    -- Local instance justification (noncanonical choice): the source differential uses the explicitly prescribed base map f.
    letI : Algebra A B := f.toAlgebra
    (ModuleCat.of B (KaehlerDifferential.DeRham.dividedPowerDifferential f δ)) →ₗ[B]
      stableStage f δ p h_nilpotent e :=
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  -- Local instance justification (noncanonical choice): quotient descent is relative to the specified base map f.
  letI : Algebra A B := f.toAlgebra
  -- Local instance justification (noncanonical choice): quotient descent at the target uses the composite base map.
  letI : Algebra A S := (q.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): restriction of the quotient relations uses the specified quotient map.
  letI : Algebra B S := q.toAlgebra
  -- Local instance justification (defeq pin): descent uses the target action stored in stableKaehlerStage.
  letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
  -- Local instance justification (defeq pin): the quotient-restriction equivalence uses the canonical compHom tower.
  letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B _ _
  let targetRelations := KaehlerDifferential.DeRham.dividedPowerRelations (q.comp f) S.dividedPowers
  (Submodule.Quotient.restrictScalarsEquiv B targetRelations).toLinearMap ∘ₗ
    (KaehlerDifferential.DeRham.dividedPowerRelations f δ).mapQ (targetRelations.restrictScalars B)
      (originalStageKaehlerMap f δ p h_nilpotent e)
      (originalStageKaehlerMap_relations f δ p h_nilpotent e)

set_option backward.isDefEq.respectTransparency false in
/-- Original differential maps commute with every stable quotient transition. -/
theorem originalStageLinearMap_comp {i j : ℕ+} (hij : j ≤ i) :
    letI : Algebra A B := f.toAlgebra
    originalStageLinearMap f δ p h_nilpotent j =
      (stableStageMap f δ p h_nilpotent hij).hom.comp
        (originalStageLinearMap f δ p h_nilpotent i) := by
  letI : Algebra A B := f.toAlgebra
  let Q := KaehlerDifferential.DeRham.dividedPowerRelations f δ
  have h : (originalStageLinearMap f δ p h_nilpotent j).comp Q.mkQ =
      ((stableStageMap f δ p h_nilpotent hij).hom.comp
        (originalStageLinearMap f δ p h_nilpotent i)).comp Q.mkQ := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation A B)
    intro b
    simp only [LinearMap.comp_apply]
    have hD (e : ℕ+) :
        let S := stableStageRing δ p h_nilpotent e
        let q : B →+* S := Ideal.Quotient.mk
          (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
        letI : Algebra A S := (q.comp f).toAlgebra
        originalStageLinearMap f δ p h_nilpotent e
            (Q.mkQ (KaehlerDifferential.D A B b)) =
          Submodule.Quotient.mk (KaehlerDifferential.D A S (q b)) := by
      let S := stableStageRing δ p h_nilpotent e
      let q : B →+* S := Ideal.Quotient.mk
        (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
      letI : Algebra A S := (q.comp f).toAlgebra
      letI : Algebra B S := q.toAlgebra
      letI : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
      letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B S _
      change Submodule.Quotient.mk (KaehlerDifferential.map A A B S
        (KaehlerDifferential.D A B b)) = _
      rw [KaehlerDifferential.map_D]
      rfl
    rw [hD j, hD i, stableStageMap_differential]
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective x
  exact congrArg (fun g => g x) h

/-- The shifted principal-power submodule lies in the kernel of the original differential comparison. -/
theorem originalStageLinearMap_pow_smul (e : ℕ+) :
    -- Local instance justification (noncanonical choice): the principal-power submodule uses the differential for the explicit base map f.
    letI : Algebra A B := f.toAlgebra
    Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ) •
        (⊤ : Submodule B (KaehlerDifferential.DeRham.dividedPowerDifferential f δ)) ≤
      LinearMap.ker (originalStageLinearMap f δ p h_nilpotent e) := by
  letI : Algebra A B := f.toAlgebra
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  letI : Algebra A S := (q.comp f).toAlgebra
  letI : Algebra B S := q.toAlgebra
  apply Submodule.smul_le.mpr
  intro r hr x _
  rw [LinearMap.mem_ker, map_smul]
  change q r • originalStageLinearMap f δ p h_nilpotent e x = 0
  have hqr : q r = 0 := by
    change (Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ)) r :
      B ⧸ Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  rw [hqr, zero_smul]

/-- The comparison from the shifted original differential quotient to a stable stage. -/
noncomputable def originalStageComparison (e : ℕ+) :
    (originalSystem f δ p).stage (offsetIndex p h_nilpotent e) ⟶
      (stableSystem f δ p h_nilpotent).stage e :=
  -- Local instance justification (noncanonical choice): quotient descent uses the differential for the specified base map f.
  letI : Algebra A B := f.toAlgebra
  ModuleCat.ofHom (X := (originalSystem f δ p).stage (offsetIndex p h_nilpotent e))
    (Y := (stableSystem f δ p h_nilpotent).stage e) <|
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ) •
      (⊤ : Submodule B (KaehlerDifferential.DeRham.dividedPowerDifferential f δ))).liftQ
      (originalStageLinearMap f δ p h_nilpotent e)
      (originalStageLinearMap_pow_smul f δ p h_nilpotent e)

set_option backward.isDefEq.respectTransparency false in
private theorem originalStageComparison_isIso (e : ℕ+) :
    IsIso (originalStageComparison f δ p h_nilpotent e) := by
  let n := DividedPowers.PrincipalCompletion.nilpotenceIndex p h_nilpotent + 1
  have hpow : Ideal.span {(p : B)} ^ n ≤ J := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (p : B ⧸ J) ^ (DividedPowers.PrincipalCompletion.nilpotenceIndex p h_nilpotent + 1) = 0
    rw [pow_succ, DividedPowers.PrincipalCompletion.nilpotenceIndex_spec, zero_mul]
  let cmp := CrystallineOmega.actualStageComparison f δ p n hpow e
  have heq : originalStageComparison f δ p h_nilpotent e = cmp.inv := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction x using Submodule.Quotient.induction_on with
      | H x => rfl
  rw [heq]
  infer_instance

/-- The Kähler map of evaluation from the completion to a stable quotient. -/
noncomputable def completionStageKaehlerMap (e : ℕ+) :
    completedKaehlerModule f p →ₗ[B] stableKaehlerStage f δ p h_nilpotent e :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let S := stableStageRing δ p h_nilpotent e
  let qB : B →+* R := algebraMap B R
  let qS : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  let ev : R →+* S := (AdicCompletion.evalₐ (Ideal.span {(p : B)}) (offsetIndex p h_nilpotent e : ℕ)).toRingHom
  -- Local instance justification (noncanonical choice): the completed Kähler module uses the prescribed composite base map.
  letI : Algebra A R := (qB.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): the stable Kähler module uses the prescribed composite quotient base map.
  letI : Algebra A S := (qS.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): evaluation induces the R-action used by the differential map.
  letI : Algebra R S := ev.toAlgebra
  -- Local instance justification (defeq pin): evaluation commutes with the original-ring algebra map, giving its base scalar tower.
  letI : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq
    (fun scalar ↦ ((AdicCompletion.evalₐ (Ideal.span {(p : B)})
      (offsetIndex p h_nilpotent e : ℕ)).commutes (f scalar)).symm)
  let target := ModuleCat.of S (KaehlerDifferential A S)
  -- Local instance justification (defeq pin): the differential map uses the R-action stored by restriction along evaluation.
  letI : Module R (KaehlerDifferential A S) := Module.compHom _ ev
  -- Local instance justification (defeq pin): the restricted evaluation action has the canonical compHom scalar tower.
  letI : IsScalarTower R S (KaehlerDifferential A S) := IsScalarTower.of_compHom R S (KaehlerDifferential A S)
  let native : ModuleCat.of R (KaehlerDifferential A R) ⟶ (ModuleCat.restrictScalars ev).obj target :=
    ModuleCat.ofHom (KaehlerDifferential.map A A R S)
  ((ModuleCat.restrictScalars qB).map native ≫
    (ModuleCat.restrictScalarsComp'App qB ev qS
      (RingHom.ext (fun scalar ↦ ((AdicCompletion.evalₐ (Ideal.span {(p : B)})
        (offsetIndex p h_nilpotent e : ℕ)).commutes scalar).symm)) target).inv).hom

/-- Evaluation carries completed divided-power relations into the stable quotient relations. -/
theorem completionStageKaehlerMap_relations (e : ℕ+) :
    let R := AdicCompletion (Ideal.span {(p : B)}) B
    let S := stableStageRing δ p h_nilpotent e
    let qB : B →+* R := algebraMap B R
    let qS : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
    -- Local instance justification (noncanonical choice): completed relations are relative to the specified composite base map.
    letI : Algebra A R := (qB.comp f).toAlgebra
    -- Local instance justification (noncanonical choice): quotient relations are relative to the specified composite quotient base map.
    letI : Algebra A S := (qS.comp f).toAlgebra
    -- Local instance justification (defeq pin): completed relation restriction uses the action stored in completedKaehlerModule.
    letI : Module B (KaehlerDifferential A R) := (completedKaehlerModule f p).isModule
    -- Local instance justification (noncanonical choice): quotient relation restriction follows the specified quotient homomorphism.
    letI : Algebra B S := qS.toAlgebra
    -- Local instance justification (defeq pin): quotient relation restriction uses the action stored in stableKaehlerStage.
    letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
    -- Local instance justification (defeq pin): completed relation restriction needs the scalar tower of its stored compHom action.
    letI : IsScalarTower B R (KaehlerDifferential A R) := IsScalarTower.of_compHom B R (KaehlerDifferential A R)
    -- Local instance justification (defeq pin): quotient relation restriction needs the scalar tower of its stored compHom action.
    letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B S (KaehlerDifferential A S)
    (KaehlerDifferential.DeRham.dividedPowerRelations (qB.comp f)
      (completedRing δ p h_nilpotent).dividedPowers).restrictScalars B ≤
      ((KaehlerDifferential.DeRham.dividedPowerRelations (qS.comp f) S.dividedPowers).restrictScalars B).comap
        (completionStageKaehlerMap f δ p h_nilpotent e) := by
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let S := stableStageRing δ p h_nilpotent e
  let qB : B →+* R := algebraMap B R
  let qS : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  letI : Algebra A R := (qB.comp f).toAlgebra
  letI : Algebra A S := (qS.comp f).toAlgebra
  letI : Algebra R S := (AdicCompletion.evalₐ (Ideal.span {(p : B)})
    (offsetIndex p h_nilpotent e : ℕ)).toAlgebra
  letI : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq
    (fun scalar ↦ ((AdicCompletion.evalₐ (Ideal.span {(p : B)})
      (offsetIndex p h_nilpotent e : ℕ)).commutes (f scalar)).symm)
  let hDP := DividedPowers.QuotientPowerTower.eval_isDPMorphism
    δ (Ideal.span {(p : B)})
    (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)
    (DividedPowers.PrincipalCompletion.stableOffset_isStable δ p h_nilpotent)
    (DividedPowers.PrincipalCompletion.stableOffset_pow_le δ p h_nilpotent)
    (completedRing δ p h_nilpotent).dividedPowers
    (DividedPowers.PrincipalCompletion.powers_isDPMorphism δ p
      (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)
      (DividedPowers.PrincipalCompletion.stableOffset_pow_le δ p h_nilpotent)) e
  have h := CrystallinePDDeRham.kaehlerMap_relations A R S
    (completedRing δ p h_nilpotent).dividedPowers S.dividedPowers hDP
  exact h

/-- Evaluation on the completed divided-power differential, with restricted scalar actions. -/
noncomputable def completionStageLinearMap (e : ℕ+) :
    completedModule f δ p h_nilpotent →ₗ[B] stableStage f δ p h_nilpotent e :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let S := stableStageRing δ p h_nilpotent e
  let qB : B →+* R := algebraMap B R
  let qS : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  -- Local instance justification (noncanonical choice): completed quotient descent uses the prescribed composite base map.
  letI : Algebra A R := (qB.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): target quotient descent uses the prescribed quotient base map.
  letI : Algebra A S := (qS.comp f).toAlgebra
  -- Local instance justification (noncanonical choice): quotient restriction at the target uses its specified quotient map.
  letI : Algebra B S := qS.toAlgebra
  -- Local instance justification (defeq pin): completed descent uses the action stored in completedKaehlerModule.
  letI : Module B (KaehlerDifferential A R) := (completedKaehlerModule f p).isModule
  -- Local instance justification (defeq pin): target descent uses the action stored in stableKaehlerStage.
  letI : Module B (KaehlerDifferential A S) := (stableKaehlerStage f δ p h_nilpotent e).isModule
  -- Local instance justification (defeq pin): completed quotient restriction uses the canonical compHom tower.
  letI : IsScalarTower B R (KaehlerDifferential A R) := IsScalarTower.of_compHom B _ _
  -- Local instance justification (defeq pin): target quotient restriction uses the canonical compHom tower.
  letI : IsScalarTower B S (KaehlerDifferential A S) := IsScalarTower.of_compHom B _ _
  let sourceRelations := KaehlerDifferential.DeRham.dividedPowerRelations (qB.comp f)
    (completedRing δ p h_nilpotent).dividedPowers
  let targetRelations := KaehlerDifferential.DeRham.dividedPowerRelations (qS.comp f) S.dividedPowers
  (Submodule.Quotient.restrictScalarsEquiv B targetRelations).toLinearMap ∘ₗ
    (sourceRelations.restrictScalars B).mapQ (targetRelations.restrictScalars B)
      (completionStageKaehlerMap f δ p h_nilpotent e)
      (completionStageKaehlerMap_relations f δ p h_nilpotent e) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv B sourceRelations).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem kaehlerMap_comp_apply
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra A R] [Algebra A S] [Algebra A T]
    [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower A R S] [IsScalarTower A R T] [IsScalarTower A S T]
    [IsScalarTower R S T] (ω : KaehlerDifferential A R) :
    KaehlerDifferential.map A A S T (KaehlerDifferential.map A A R S ω) =
      KaehlerDifferential.map A A R T ω := by
  have h : ((KaehlerDifferential.map A A S T).restrictScalars R).comp
      (KaehlerDifferential.map A A R S) = KaehlerDifferential.map A A R T := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation A R)
    intro r
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply R S T]
  exact congrArg (fun g => g ω) h

set_option backward.isDefEq.respectTransparency false in
private theorem completion_eval_compat (I : Ideal B) {m n : ℕ} (h : m ≤ n)
    (r : AdicCompletion I B) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n r) =
      AdicCompletion.evalₐ I m r := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I B r
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
  exact congrArg (Ideal.Quotient.factor
    (show (I ^ m • ⊤ : Ideal B) ≤ I ^ m by simp)) (AdicCompletion.AdicCauchySequence.mk_eq_mk h a)

set_option backward.isDefEq.respectTransparency false in
/-- Completed differential evaluations commute with every stable quotient transition. -/
theorem completionStageLinearMap_comp {i j : ℕ+} (hij : j ≤ i) :
    completionStageLinearMap f δ p h_nilpotent j =
      (stableStageMap f δ p h_nilpotent hij).hom.comp
        (completionStageLinearMap f δ p h_nilpotent i) := by
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let Si := stableStageRing δ p h_nilpotent i
  let Sj := stableStageRing δ p h_nilpotent j
  let qB : B →+* R := algebraMap B R
  let qi : B →+* Si := Ideal.Quotient.mk
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent i : ℕ))
  let qj : B →+* Sj := Ideal.Quotient.mk
    (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent j : ℕ))
  let evi : R →+* Si := (AdicCompletion.evalₐ (Ideal.span {(p : B)})
    (offsetIndex p h_nilpotent i : ℕ)).toRingHom
  let evj : R →+* Sj := (AdicCompletion.evalₐ (Ideal.span {(p : B)})
    (offsetIndex p h_nilpotent j : ℕ)).toRingHom
  let φ : Si →+* Sj := stableStageRingHom δ p h_nilpotent hij
  letI : Algebra A R := (qB.comp f).toAlgebra
  letI : Algebra A Si := (qi.comp f).toAlgebra
  letI : Algebra A Sj := (qj.comp f).toAlgebra
  letI : Algebra R Si := evi.toAlgebra
  letI : Algebra R Sj := evj.toAlgebra
  letI : Algebra Si Sj := φ.toAlgebra
  letI : IsScalarTower A R Si := IsScalarTower.of_algebraMap_eq
    (fun a => ((AdicCompletion.evalₐ (Ideal.span {(p : B)})
      (offsetIndex p h_nilpotent i : ℕ)).commutes (f a)).symm)
  letI : IsScalarTower A R Sj := IsScalarTower.of_algebraMap_eq
    (fun a => ((AdicCompletion.evalₐ (Ideal.span {(p : B)})
      (offsetIndex p h_nilpotent j : ℕ)).commutes (f a)).symm)
  letI : IsScalarTower A Si Sj := IsScalarTower.of_algebraMap_eq
    (fun a => (Ideal.Quotient.factor_mk
      (Ideal.pow_le_pow_right (Nat.add_le_add_right hij
        (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent))) (f a)).symm)
  letI : IsScalarTower R Si Sj := IsScalarTower.of_algebraMap_eq
    (fun r => (completion_eval_compat (Ideal.span {(p : B)})
      (Nat.add_le_add_right hij (DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent)) r).symm)
  letI : Algebra B Si := qi.toAlgebra
  letI : Algebra B Sj := qj.toAlgebra
  letI : Module B (KaehlerDifferential A R) := (completedKaehlerModule f p).isModule
  letI : Module B (KaehlerDifferential A Si) := (stableKaehlerStage f δ p h_nilpotent i).isModule
  letI : Module B (KaehlerDifferential A Sj) := (stableKaehlerStage f δ p h_nilpotent j).isModule
  letI : IsScalarTower B R (KaehlerDifferential A R) := IsScalarTower.of_compHom B R _
  letI : IsScalarTower B Si (KaehlerDifferential A Si) := IsScalarTower.of_compHom B Si _
  letI : IsScalarTower B Sj (KaehlerDifferential A Sj) := IsScalarTower.of_compHom B Sj _
  ext ω
  induction ω using Submodule.Quotient.induction_on with
  | H ω =>
    change Submodule.Quotient.mk (KaehlerDifferential.map A A R Sj ω) =
      Submodule.Quotient.mk
        (KaehlerDifferential.map A A Si Sj (KaehlerDifferential.map A A R Si ω))
    exact congrArg Submodule.Quotient.mk (kaehlerMap_comp_apply R Si Sj ω).symm

/-- The shifted completed principal-power submodule lies in the evaluation differential kernel. -/
theorem completionStageLinearMap_pow_smul (e : ℕ+) :
    let R := AdicCompletion (Ideal.span {(p : B)}) B
    -- Local instance justification (noncanonical choice): the completed differential quotient is relative to the prescribed composite base map.
    letI : Algebra A R := ((algebraMap B R).comp f).toAlgebra
    -- Local instance justification (defeq pin): kernel containment uses the B-action stored in completedModule.
    letI : Module B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule
    -- Local instance justification (defeq pin): prevent the raw quotient SMul instance from replacing the bundled completion action in the scalar tower.
    letI : SMul B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule.toSMul
    -- Local instance justification (defeq pin): the restricted kernel submodule needs the scalar tower of the stored compHom action.
    letI : IsScalarTower B R (completedDifferential f δ p h_nilpotent) :=
      IsScalarTower.of_compHom B R (completedDifferential f δ p h_nilpotent)
    (Ideal.span {(p : R)} ^ (offsetIndex p h_nilpotent e : ℕ) •
      (⊤ : Submodule R (completedDifferential f δ p h_nilpotent))).restrictScalars B ≤
      LinearMap.ker (completionStageLinearMap f δ p h_nilpotent e) := by
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let S := stableStageRing δ p h_nilpotent e
  let q : B →+* S := Ideal.Quotient.mk (Ideal.span {(p : B)} ^ (offsetIndex p h_nilpotent e : ℕ))
  letI : Algebra A R := ((algebraMap B R).comp f).toAlgebra
  letI : Algebra A S := (q.comp f).toAlgebra
  letI : Algebra B S := q.toAlgebra
  letI : Module B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule
  letI : SMul B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule.toSMul
  letI : IsScalarTower B R (completedDifferential f δ p h_nilpotent) :=
    IsScalarTower.of_compHom B R _
  change ∀ ω, ω ∈ Ideal.span {(p : R)} ^ (offsetIndex p h_nilpotent e : ℕ) •
      (⊤ : Submodule R (completedDifferential f δ p h_nilpotent)) →
    completionStageLinearMap f δ p h_nilpotent e ω = 0
  intro ω hω
  refine Submodule.smul_induction_on hω ?_ ?_
  · intro r hr x _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨s, rfl⟩ := hr
    rw [mul_smul]
    change completionStageLinearMap f δ p h_nilpotent e
      (((p : B) ^ (offsetIndex p h_nilpotent e : ℕ)) • (s • x)) = 0
    have hq : q ((p : B) ^ (offsetIndex p h_nilpotent e : ℕ)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    exact ((completionStageLinearMap f δ p h_nilpotent e).map_smul _ _).trans
      ((congrArg (fun a : S ↦ a • completionStageLinearMap f δ p h_nilpotent e (s • x)) hq).trans
        (zero_smul S _))
  · intro x y hx hy
    exact ((completionStageLinearMap f δ p h_nilpotent e).map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))

/-- The comparison from the shifted completed differential quotient to a stable stage. -/
noncomputable def completionStageComparison (e : ℕ+) :
    (completedSystem f δ p h_nilpotent).stage (offsetIndex p h_nilpotent e) ⟶
      (stableSystem f δ p h_nilpotent).stage e :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  -- Local instance justification (noncanonical choice): the completed quotient system uses the prescribed composite base map.
  letI : Algebra A R := ((algebraMap B R).comp f).toAlgebra
  -- Local instance justification (defeq pin): quotient descent uses the completed module's stored B-action.
  letI : Module B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule
  -- Local instance justification (defeq pin): prevent the raw quotient SMul instance from replacing the bundled completion action in quotient restriction.
  letI : SMul B (completedDifferential f δ p h_nilpotent) := (completedModule f δ p h_nilpotent).isModule.toSMul
  -- Local instance justification (defeq pin): completed quotient restriction uses the canonical compHom tower.
  letI : IsScalarTower B R (completedDifferential f δ p h_nilpotent) := IsScalarTower.of_compHom B _ _
  let relations := Ideal.span {(p : R)} ^ (offsetIndex p h_nilpotent e : ℕ) •
    (⊤ : Submodule R (completedDifferential f δ p h_nilpotent))
  ModuleCat.ofHom (X := (completedSystem f δ p h_nilpotent).stage (offsetIndex p h_nilpotent e))
    (Y := (stableSystem f δ p h_nilpotent).stage e) <| (relations.restrictScalars B).liftQ
    (completionStageLinearMap f δ p h_nilpotent e)
    (completionStageLinearMap_pow_smul f δ p h_nilpotent e) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv B relations).symm.toLinearMap

variable [Fact (Nat.Prime p)] [Algebra (Int.LocalizationAtPrime p) A]

set_option backward.isDefEq.respectTransparency false in
/-- The shifted original quotient comparisons define a natural cone over the stable differential system. -/
theorem originalStageComparison_naturality {index target : OrderDual ℕ+} (transition : index ⟶ target) :
    𝟙 (limit (originalSystem f δ p)) ≫
        ((originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent (OrderDual.ofDual target)) ≫
          originalStageComparison f δ p h_nilpotent (OrderDual.ofDual target)) =
      ((originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent (OrderDual.ofDual index)) ≫
        originalStageComparison f δ p h_nilpotent (OrderDual.ofDual index)) ≫
          (stableSystem f δ p h_nilpotent).map transition := by
  let i := OrderDual.ofDual index
  let j := OrderDual.ofDual target
  have hij : j ≤ i := leOfHom transition
  let shifted : OrderDual.toDual (offsetIndex p h_nilpotent i) ⟶
      OrderDual.toDual (offsetIndex p h_nilpotent j) :=
    homOfLE (show offsetIndex p h_nilpotent j ≤ offsetIndex p h_nilpotent i from
      Nat.add_le_add_right hij _)
  have hproj : (originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent i) ≫
      (originalSystem f δ p).map shifted =
        (originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent j) :=
    limit.w (originalSystem f δ p) shifted
  have hstage : (originalSystem f δ p).map shifted ≫
      originalStageComparison f δ p h_nilpotent j =
        originalStageComparison f δ p h_nilpotent i ≫
          (stableSystem f δ p h_nilpotent).map transition := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change originalStageLinearMap f δ p h_nilpotent j x =
        stableStageMap f δ p h_nilpotent hij (originalStageLinearMap f δ p h_nilpotent i x)
      exact congrArg (fun g => g x) (originalStageLinearMap_comp f δ p h_nilpotent hij)
  calc
    _ = ((originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent i) ≫
        (originalSystem f δ p).map shifted) ≫ originalStageComparison f δ p h_nilpotent j := by
      simpa only [Category.id_comp] using
        congrArg (fun g => g ≫ originalStageComparison f δ p h_nilpotent j) hproj.symm
    _ = _ := by rw [Category.assoc, hstage, ← Category.assoc]


/-- The cone induced by the shifted original differential quotient comparisons. -/
noncomputable def originalLimitComparisonCone : Cone (stableSystem f δ p h_nilpotent) where
  pt := limit (originalSystem f δ p)
  π :=
    { app := fun index ↦
        (originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent (OrderDual.ofDual index)) ≫
          originalStageComparison f δ p h_nilpotent (OrderDual.ofDual index)
      naturality := fun _ _ transition ↦ originalStageComparison_naturality f δ p h_nilpotent transition }

/-- The canonical map from the original differential quotient limit to the stable quotient differential limit. -/
noncomputable def originalLimitComparison :
    limit (originalSystem f δ p) ⟶ limit (stableSystem f δ p h_nilpotent) :=
  limit.lift (stableSystem f δ p h_nilpotent) (originalLimitComparisonCone f δ p h_nilpotent)

/-- The original limit comparison projects to its shifted-stage quotient comparison. -/
theorem originalLimitComparison_comp_limitProjection (e : ℕ+) :
    originalLimitComparison f δ p h_nilpotent ≫ (stableSystem f δ p h_nilpotent).limitProjection e =
      (originalSystem f δ p).limitProjection (offsetIndex p h_nilpotent e) ≫
        originalStageComparison f δ p h_nilpotent e := by
  exact limit.lift_π (originalLimitComparisonCone f δ p h_nilpotent) (OrderDual.toDual e)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison from original differential quotients to stable quotient differentials is invertible. -/
instance originalLimitComparison_isIso : IsIso (originalLimitComparison f δ p h_nilpotent) := by
  let shift : OrderDual ℕ+ ⥤ OrderDual ℕ+ :=
    { obj i := OrderDual.toDual (offsetIndex p h_nilpotent (OrderDual.ofDual i))
      map t := homOfLE (show offsetIndex p h_nilpotent (OrderDual.ofDual _) ≤
          offsetIndex p h_nilpotent (OrderDual.ofDual _) from
        Nat.add_le_add_right (leOfHom t) _)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  letI : shift.Initial := Functor.initial_of_exists_of_isCofiltered shift
    (fun i => ⟨i, ⟨homOfLE (show OrderDual.ofDual i ≤
      offsetIndex p h_nilpotent (OrderDual.ofDual i) from Nat.le_add_right _ _)⟩⟩)
    (fun {_} {c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩)
  let α : shift ⋙ originalSystem f δ p ⟶ stableSystem f δ p h_nilpotent :=
    { app i := originalStageComparison f δ p h_nilpotent (OrderDual.ofDual i)
      naturality := by
        intro i j t
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          change originalStageLinearMap f δ p h_nilpotent (OrderDual.ofDual j) x =
            stableStageMap f δ p h_nilpotent (leOfHom t)
              (originalStageLinearMap f δ p h_nilpotent (OrderDual.ofDual i) x)
          exact congrArg (fun g => g x) (originalStageLinearMap_comp f δ p h_nilpotent (leOfHom t)) }
  letI : ∀ i, IsIso (α.app i) := fun i => originalStageComparison_isIso f δ p h_nilpotent (OrderDual.ofDual i)
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  have heq : originalLimitComparison f δ p h_nilpotent =
      limit.pre (originalSystem f δ p) shift ≫ limMap α := by
    apply limit.hom_ext
    intro i
    rw [Category.assoc, limMap_π, ← Category.assoc, limit.pre_π]
    exact originalLimitComparison_comp_limitProjection f δ p h_nilpotent (OrderDual.ofDual i)
  rw [heq]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The shifted completed quotient comparisons define a natural cone over the stable differential system. -/
theorem completionStageComparison_naturality {index target : OrderDual ℕ+} (transition : index ⟶ target) :
    𝟙 (limit (completedSystem f δ p h_nilpotent)) ≫
        ((completedSystem f δ p h_nilpotent).limitProjection
          (offsetIndex p h_nilpotent (OrderDual.ofDual target)) ≫
            completionStageComparison f δ p h_nilpotent (OrderDual.ofDual target)) =
      ((completedSystem f δ p h_nilpotent).limitProjection
        (offsetIndex p h_nilpotent (OrderDual.ofDual index)) ≫
          completionStageComparison f δ p h_nilpotent (OrderDual.ofDual index)) ≫
            (stableSystem f δ p h_nilpotent).map transition := by
  let i := OrderDual.ofDual index
  let j := OrderDual.ofDual target
  have hij : j ≤ i := leOfHom transition
  let shifted : OrderDual.toDual (offsetIndex p h_nilpotent i) ⟶
      OrderDual.toDual (offsetIndex p h_nilpotent j) :=
    homOfLE (show offsetIndex p h_nilpotent j ≤ offsetIndex p h_nilpotent i from
      Nat.add_le_add_right hij _)
  have hproj : (completedSystem f δ p h_nilpotent).limitProjection (offsetIndex p h_nilpotent i) ≫
      (completedSystem f δ p h_nilpotent).map shifted =
        (completedSystem f δ p h_nilpotent).limitProjection (offsetIndex p h_nilpotent j) :=
    limit.w (completedSystem f δ p h_nilpotent) shifted
  have hstage : (completedSystem f δ p h_nilpotent).map shifted ≫
      completionStageComparison f δ p h_nilpotent j =
        completionStageComparison f δ p h_nilpotent i ≫
          (stableSystem f δ p h_nilpotent).map transition := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change completionStageLinearMap f δ p h_nilpotent j x =
        stableStageMap f δ p h_nilpotent hij (completionStageLinearMap f δ p h_nilpotent i x)
      exact congrArg (fun g => g x) (completionStageLinearMap_comp f δ p h_nilpotent hij)
  calc
    _ = ((completedSystem f δ p h_nilpotent).limitProjection (offsetIndex p h_nilpotent i) ≫
        (completedSystem f δ p h_nilpotent).map shifted) ≫ completionStageComparison f δ p h_nilpotent j := by
      simpa only [Category.id_comp] using
        congrArg (fun g => g ≫ completionStageComparison f δ p h_nilpotent j) hproj.symm
    _ = _ := by rw [Category.assoc, hstage, ← Category.assoc]


/-- The cone induced by the shifted completed differential quotient comparisons. -/
noncomputable def completionLimitComparisonCone : Cone (stableSystem f δ p h_nilpotent) where
  pt := limit (completedSystem f δ p h_nilpotent)
  π :=
    { app := fun index ↦
        (completedSystem f δ p h_nilpotent).limitProjection
          (offsetIndex p h_nilpotent (OrderDual.ofDual index)) ≫
            completionStageComparison f δ p h_nilpotent (OrderDual.ofDual index)
      naturality := fun _ _ transition ↦ completionStageComparison_naturality f δ p h_nilpotent transition }

/-- The canonical map from the completed differential quotient limit to the stable quotient differential limit. -/
noncomputable def completionLimitComparison :
    limit (completedSystem f δ p h_nilpotent) ⟶ limit (stableSystem f δ p h_nilpotent) :=
  limit.lift (stableSystem f δ p h_nilpotent) (completionLimitComparisonCone f δ p h_nilpotent)

/-- The completed limit comparison projects to its shifted-stage evaluation comparison. -/
theorem completionLimitComparison_comp_limitProjection (e : ℕ+) :
    completionLimitComparison f δ p h_nilpotent ≫ (stableSystem f δ p h_nilpotent).limitProjection e =
      (completedSystem f δ p h_nilpotent).limitProjection (offsetIndex p h_nilpotent e) ≫
        completionStageComparison f δ p h_nilpotent e := by
  exact limit.lift_π (completionLimitComparisonCone f δ p h_nilpotent) (OrderDual.toDual e)

/-- The canonical comparison from completed differential quotients to stable quotient differentials is invertible. -/
instance completionLimitComparison_isIso : IsIso (completionLimitComparison f δ p h_nilpotent) := sorry

end DividedPowerDifferential
