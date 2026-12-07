module

public import ReasLib.RingTheory.DividedPowers.Envelope
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

/-- A divided-power envelope is universal when every compatible map from the presentation
factors uniquely through its envelope carrier. -/
def DividedPowerEnvelope.IsUniversal
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B)
    {J : Ideal B} (hIJ : Ideal.map f I ≤ J)
    (E : DividedPowerEnvelope I γ f J hIJ) : Prop :=
  ∀ {T : DividedPowerRing.{u}} (φ : B →+* T),
    DividedPowers.IsDPMorphism γ T.dividedPowers (φ.comp f) →
    Ideal.map φ J ≤ T.ideal →
    ∃! ψ : E.D ⟶ T, ψ.toRingHom.comp E.toD = φ

/-- The universal mapping-property specification unfolds to the existence and uniqueness of
divided-power lifts through the envelope. -/
theorem DividedPowerEnvelope.IsUniversal_def
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B)
    {J : Ideal B} (hIJ : Ideal.map f I ≤ J)
    (E : DividedPowerEnvelope I γ f J hIJ) :
    DividedPowerEnvelope.IsUniversal γ f hIJ E ↔
      ∀ {T : DividedPowerRing.{u}} (φ : B →+* T),
        DividedPowers.IsDPMorphism γ T.dividedPowers (φ.comp f) →
        Ideal.map φ J ≤ T.ideal →
        ∃! ψ : E.D ⟶ T, ψ.toRingHom.comp E.toD = φ := Iff.rfl

namespace DividedPowerEnvelope

open DividedPowers

namespace Construction

variable {A B : Type u} [CommRing A] [CommRing B]
variable {I : Ideal A} (γ : DividedPowers I) (f : A →+* B)
variable (J : Ideal B) (hIJ : Ideal.map f I ≤ J)

/-- The free divided-power algebra has one variable for each element of `J`.
The coefficient ring initially has divided powers only on zero. -/
abbrev Free := DPPolynomial B J

/-- The divided-power ideal before imposing the presentation relations. -/
abbrev freeIdeal : Ideal (Free J) := DPPolynomial.ideal B J ⊥

/-- The existing canonical owner supplies the divided powers on the free algebra. -/
abbrev freePowers : DividedPowers (freeIdeal J) :=
  DPPolynomial.dividedPowers (dividedPowersBot _)

/-- Relations identifying each variable with its coefficient and imposing compatibility
with every positive divided power in the base. No finiteness of `J` is required. -/
def relations : Set (Free J) :=
  Set.range (fun j : J ↦ DPPolynomial.X B j - algebraMap B (Free J) j) ∪
    {r | ∃ (a : I) (n : ℕ+), r =
      DPPolynomial.dp B n (⟨f a, hIJ (Ideal.mem_map_of_mem f a.property)⟩ : J) -
        algebraMap B (Free J) (f (γ.dpow n a))}

/-- The smallest ideal containing the relations whose intersection with the free
PD ideal is stable under positive divided powers. -/
def relationIdeal : Ideal (Free J) :=
  sInf {K : Ideal (Free J) | Ideal.span (relations γ f J hIJ) ≤ K ∧
    IsSubDPIdeal (freePowers J) (K ⊓ freeIdeal J)}

/-- All presentation and base-PD relations vanish in the saturated quotient. -/
theorem span_le_relationIdeal :
    Ideal.span (relations γ f J hIJ) ≤ relationIdeal γ f J hIJ := by
  exact le_sInf fun K hK ↦ hK.1

/-- Saturation makes the quotient divided powers well defined. -/
theorem relationIdeal_isSubDPIdeal :
    IsSubDPIdeal (freePowers J) (relationIdeal γ f J hIJ ⊓ freeIdeal J) := by
  refine ⟨inf_le_right, ?_⟩
  intro n hn x hx
  refine ⟨?_, (freePowers J).dpow_mem hn hx.2⟩
  change _ ∈ (sInf _ : Ideal (Free J))
  rw [Ideal.mem_sInf]
  intro K hK
  exact (hK.2.dpow_mem n hn ⟨(sInf_le hK) hx.1, hx.2⟩).1

/-- The explicit quotient carrier of the relative envelope. -/
abbrev Ring := Free J ⧸ relationIdeal γ f J hIJ

/-- The quotient divided-power ring, constructed by the existing quotient owner. -/
def ring : DividedPowerRing.{u} :=
  DividedPowerRing.of (Ring γ f J hIJ)
    ((freeIdeal J).map (Ideal.Quotient.mk (relationIdeal γ f J hIJ)))
    (DividedPowers.Quotient.dividedPowers (freePowers J)
      (relationIdeal_isSubDPIdeal γ f J hIJ))

/-- The coefficient map into the saturated quotient. -/
def toRing : B →+* ring γ f J hIJ :=
  (Ideal.Quotient.mk (relationIdeal γ f J hIJ)).comp (algebraMap B (Free J))

/-- Each element of `J` is represented by its positive variable in the quotient. -/
theorem toRing_mem (j : J) : toRing γ f J hIJ j ∈ (ring γ f J hIJ).ideal := by
  have hr : DPPolynomial.X B j - algebraMap B (Free J) j ∈
      relationIdeal γ f J hIJ :=
    span_le_relationIdeal γ f J hIJ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  have heq : Ideal.Quotient.mk (relationIdeal γ f J hIJ) (DPPolynomial.X B j) =
      toRing γ f J hIJ j := by
    change Ideal.Quotient.mk (relationIdeal γ f J hIJ) (DPPolynomial.X B j) =
      Ideal.Quotient.mk (relationIdeal γ f J hIJ) (algebraMap B (Free J) j)
    apply sub_eq_zero.mp
    simpa only [map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hr
  rw [← heq]
  exact Ideal.mem_map_of_mem _ (DPPolynomial.X_mem_ideal B J ⊥ j)

/-- The coefficient map carries the presentation ideal into the quotient PD ideal. -/
theorem toRing_ideal : Ideal.map (toRing γ f J hIJ) J ≤ (ring γ f J hIJ).ideal := by
  rw [Ideal.map_le_iff_le_comap]
  exact fun j hj ↦ toRing_mem γ f J hIJ ⟨j, hj⟩

/-- The imposed base relations make the actual coefficient map a PD morphism. -/
theorem base_isDPMorphism :
    IsDPMorphism γ (ring γ f J hIJ).dividedPowers ((toRing γ f J hIJ).comp f) := by
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [← Ideal.map_map]
    exact (Ideal.map_mono hIJ).trans (toRing_ideal γ f J hIJ)
  · intro n hn a ha
    let j : J := ⟨f a, hIJ (Ideal.mem_map_of_mem f ha)⟩
    have hr : DPPolynomial.dp B n j - algebraMap B (Free J) (f (γ.dpow n a)) ∈
        relationIdeal γ f J hIJ :=
      span_le_relationIdeal γ f J hIJ
        (Ideal.subset_span (Or.inr ⟨⟨a, ha⟩, ⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩))
    have hX : Ideal.Quotient.mk (relationIdeal γ f J hIJ) (DPPolynomial.X B j) =
        toRing γ f J hIJ (f a) := by
      change Ideal.Quotient.mk (relationIdeal γ f J hIJ) (DPPolynomial.X B j) =
        Ideal.Quotient.mk (relationIdeal γ f J hIJ) (algebraMap B (Free J) j)
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact span_le_relationIdeal γ f J hIJ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    change (ring γ f J hIJ).dividedPowers.dpow n (toRing γ f J hIJ (f a)) = _
    rw [← hX]
    change (DividedPowers.Quotient.dividedPowers (freePowers J)
      (relationIdeal_isSubDPIdeal γ f J hIJ)).dpow n _ = _
    rw [DividedPowers.Quotient.dpow_apply _ _ (DPPolynomial.X_mem_ideal B J ⊥ j)]
    rw [DPPolynomial.dividedPowers_dpow_X]
    change Ideal.Quotient.mk (relationIdeal γ f J hIJ) (DPPolynomial.dp B n j) =
      Ideal.Quotient.mk (relationIdeal γ f J hIJ)
        (algebraMap B (Free J) (f (γ.dpow n a)))
    apply sub_eq_zero.mp
    simpa only [map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hr

/-- Any ring map is compatible with divided powers on the zero ideal in its source. -/
theorem bot_isDPMorphism {T : DividedPowerRing.{u}} (φ : B →+* T) :
    IsDPMorphism (dividedPowersBot _) T.dividedPowers φ := by
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨by simp, ?_⟩
  intro n hn a ha
  have ha0 : a = 0 := Ideal.mem_bot.mp ha
  subst a
  rw [map_zero, T.dividedPowers.dpow_eval_zero hn,
    (dividedPowersBot _).dpow_eval_zero hn, map_zero]

/-- The free evaluation map is the existing explicit divided-power polynomial lift. -/
def freeLift {T : DividedPowerRing.{u}} (φ : B →+* T)
    (hφ : Ideal.map φ J ≤ T.ideal) : Free J →+* T :=
  DPPolynomial.lift (DPMorphism.mk' (bot_isDPMorphism φ))
    (fun j ↦ ⟨φ j, hφ (Ideal.mem_map_of_mem φ j.property)⟩)

/-- A compatible evaluation kills the saturated presentation ideal. -/
theorem relationIdeal_le_ker {T : DividedPowerRing.{u}} (φ : B →+* T)
    (hbase : IsDPMorphism γ T.dividedPowers (φ.comp f))
    (hφ : Ideal.map φ J ≤ T.ideal) :
    relationIdeal γ f J hIJ ≤ RingHom.ker (freeLift J φ hφ) := by
  let g := freeLift J φ hφ
  have hg : IsDPMorphism (freePowers J) T.dividedPowers g :=
    DPPolynomial.lift_isDPMorphism (DPPolynomial.dividedPowers_isCanonical _) _ _
  have hc (b : B) : g (algebraMap B (Free J) b) = φ b :=
    RingHom.congr_fun (DPPolynomial.lift_comp_algebraMap
      (DPMorphism.mk' (bot_isDPMorphism φ))
      (fun j : J ↦ (⟨φ j, hφ (Ideal.mem_map_of_mem φ j.property)⟩ : T.ideal))) b
  apply sInf_le
  constructor
  · rw [Ideal.span_le]
    intro r hr
    rcases hr with ⟨j, rfl⟩ | ⟨a, n, rfl⟩
    · change g (_ - _) = 0
      rw [map_sub, hc]
      change DPPolynomial.lift _ _ (DPPolynomial.X B j) - φ j = 0
      rw [DPPolynomial.lift_X]
      exact sub_self _
    · change g (_ - _) = 0
      rw [map_sub, hc]
      change DPPolynomial.lift _ _ (DPPolynomial.dp B n _) - φ (f (γ.dpow n a)) = 0
      rw [DPPolynomial.lift_dp]
      exact sub_eq_zero.mpr (hbase.dpow_comp a a.property)
  · refine ⟨inf_le_right, ?_⟩
    intro n hn x hx
    refine ⟨?_, (freePowers J).dpow_mem hn hx.2⟩
    change g ((freePowers J).dpow n x) = 0
    rw [hg.map_dpow hx.2,
      RingHom.mem_ker.mp hx.1, T.dividedPowers.dpow_eval_zero hn]

/-- The explicit factorization of any compatible evaluation through the quotient. -/
def lift {T : DividedPowerRing.{u}} (φ : B →+* T)
    (hbase : IsDPMorphism γ T.dividedPowers (φ.comp f))
    (hφ : Ideal.map φ J ≤ T.ideal) : ring γ f J hIJ →+* T :=
  Ideal.Quotient.lift _ (freeLift J φ hφ)
    (fun a ha ↦ RingHom.mem_ker.mp (relationIdeal_le_ker γ f J hIJ φ hbase hφ ha))

/-- The factorization preserves the quotient divided powers. -/
theorem lift_isDPMorphism {T : DividedPowerRing.{u}} (φ : B →+* T)
    (hbase : IsDPMorphism γ T.dividedPowers (φ.comp f))
    (hφ : Ideal.map φ J ≤ T.ideal) :
    IsDPMorphism (ring γ f J hIJ).dividedPowers T.dividedPowers
      (lift γ f J hIJ φ hbase hφ) := by
  apply DividedPowers.IsDPMorphism.of_comp (freePowers J)
    (ring γ f J hIJ).dividedPowers T.dividedPowers
    (Ideal.Quotient.mk (relationIdeal γ f J hIJ))
    (lift γ f J hIJ φ hbase hφ) rfl
    (DividedPowers.Quotient.isDPMorphism _ (relationIdeal_isSubDPIdeal γ f J hIJ))
  exact DPPolynomial.lift_isDPMorphism (DPPolynomial.dividedPowers_isCanonical _) _ _

/-- Restricting the factorization to coefficients recovers the specified map. -/
theorem lift_comp_toRing {T : DividedPowerRing.{u}} (φ : B →+* T)
    (hbase : IsDPMorphism γ T.dividedPowers (φ.comp f))
    (hφ : Ideal.map φ J ≤ T.ideal) :
    (lift γ f J hIJ φ hbase hφ).comp (toRing γ f J hIJ) = φ := by
  rw [lift, toRing, ← RingHom.comp_assoc, Ideal.Quotient.lift_comp_mk]
  exact DPPolynomial.lift_comp_algebraMap _ _

/-- The ordinary quotient annihilates `J`. -/
theorem quotient_ideal : Ideal.map (Ideal.Quotient.mk J) J ≤ (⊥ : Ideal (B ⧸ J)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro j hj
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hj

/-- The base map to the ordinary quotient is compatible with its zero divided powers. -/
theorem quotient_base_isDPMorphism (hIJ : Ideal.map f I ≤ J) :
    IsDPMorphism γ (dividedPowersBot _) ((Ideal.Quotient.mk J).comp f) := by
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [← Ideal.map_map]
    exact (Ideal.map_mono hIJ).trans (quotient_ideal J)
  · intro n hn a ha
    have hz : Ideal.Quotient.mk J (f a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ (Ideal.mem_map_of_mem f ha))
    change (dividedPowersBot _).dpow n (Ideal.Quotient.mk J (f a)) = _
    rw [hz, (dividedPowersBot _).dpow_eval_zero hn]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hIJ (Ideal.mem_map_of_mem f (γ.dpow_mem hn ha)))).symm

end Construction

/-- For a universal envelope, the distinguished PD ideal is exactly the kernel of the
quotient map (Stacks 07HA). Only annihilation of that ideal is required in the diagram data. -/
theorem ker_toQuotient
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B)
    {J : Ideal B} (hIJ : Ideal.map f I ≤ J)
    (E : DividedPowerEnvelope I γ f J hIJ) (hE : IsUniversal γ f hIJ E) :
    RingHom.ker E.toQuotient = E.D.ideal := by
  let T := DividedPowerRing.of (E.D ⧸ E.D.ideal) ⊥ (dividedPowersBot _)
  let q : E.D →+* T := Ideal.Quotient.mk E.D.ideal
  have hq : IsDPMorphism E.D.dividedPowers T.dividedPowers q :=
    Construction.quotient_base_isDPMorphism E.D.dividedPowers (RingHom.id E.D)
      E.D.ideal (by rw [Ideal.map_id])
  let g : (B ⧸ J) →+* T := Ideal.Quotient.lift J (q.comp E.toD)
    (fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (E.ideal_map (Ideal.mem_map_of_mem E.toD hb)))
  let m : E.D ⟶ T := DPMorphism.mk' hq
  let n : E.D ⟶ T := DPMorphism.mk'
    ((Construction.bot_isDPMorphism (T := T) g).comp T.dividedPowers
      (E.toQuotient_isDPMorphism γ f hIJ))
  have hbase : IsDPMorphism γ T.dividedPowers ((q.comp E.toD).comp f) := by
    rw [RingHom.comp_assoc, ← E.base_toD]
    exact hq.comp T.dividedPowers E.base.isDPMorphism
  have hJ : Ideal.map (q.comp E.toD) J ≤ T.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono E.ideal_map).trans hq.ideal_comp
  obtain ⟨ψ, _, huniq⟩ := hE (q.comp E.toD) hbase hJ
  have hn : n.toRingHom.comp E.toD = q.comp E.toD := by
    change (g.comp E.toQuotient).comp E.toD = _
    rw [RingHom.comp_assoc, E.quotient_comp]
    rfl
  have hmn : m = n := (huniq m rfl).trans (huniq n hn).symm
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    calc
      q x = g (E.toQuotient x) := congrArg (fun k : E.D ⟶ T ↦ k.toRingHom x) hmn
      _ = 0 := by rw [RingHom.mem_ker.mp hx, map_zero]
  · exact E.quotient_ideal

/-- The general relative PD envelope: a quotient of the existing indexed `DPPolynomial`
by the PD saturation of the presentation and base-compatibility relations. -/
def canonical
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B) (J : Ideal B)
    (hIJ : Ideal.map f I ≤ J) : DividedPowerEnvelope I γ f J hIJ where
  D := Construction.ring γ f J hIJ
  base := DPMorphism.mk' (Construction.base_isDPMorphism γ f J hIJ)
  toD := Construction.toRing γ f J hIJ
  toQuotient := Construction.lift (T := DividedPowerRing.of (B ⧸ J) ⊥
    (dividedPowersBot _)) γ f J hIJ (Ideal.Quotient.mk J)
    (Construction.quotient_base_isDPMorphism γ f J hIJ) (Construction.quotient_ideal J)
  base_toD := rfl
  ideal_map := Construction.toRing_ideal γ f J hIJ
  quotient_comp := Construction.lift_comp_toRing γ f J hIJ _ _ _
  quotient_ideal := by
    have h := (Construction.lift_isDPMorphism (T := DividedPowerRing.of (B ⧸ J) ⊥
      (dividedPowersBot _)) γ f J hIJ (Ideal.Quotient.mk J)
      (Construction.quotient_base_isDPMorphism γ f J hIJ)
      (Construction.quotient_ideal J)).ideal_comp
    exact Ideal.map_le_iff_le_comap.mp h

/-- A PD morphism from the saturated quotient is determined by its coefficient map. -/
theorem canonical_hom_ext
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B) (J : Ideal B)
    (hIJ : Ideal.map f I ≤ J) {T : DividedPowerRing.{u}}
    (g h : (canonical γ f J hIJ).D ⟶ T)
    (heq : g.toRingHom.comp (canonical γ f J hIJ).toD =
      h.toRingHom.comp (canonical γ f J hIJ).toD) : g = h := by
  let q : DPMorphism (Construction.freePowers J)
      (canonical γ f J hIJ).D.dividedPowers :=
    DPMorphism.mk' (DividedPowers.Quotient.isDPMorphism _
      (Construction.relationIdeal_isSubDPIdeal γ f J hIJ))
  let φ := g.toRingHom.comp (canonical γ f J hIJ).toD
  have hφ : Ideal.map φ J ≤ T.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (canonical γ f J hIJ).ideal_map).trans g.ideal_comp
  let b := DPMorphism.mk' (Construction.bot_isDPMorphism φ)
  let x : J → T.ideal := fun j ↦ ⟨φ j, hφ (Ideal.mem_map_of_mem φ j.property)⟩
  have hqX (j : J) : q (DPPolynomial.X B j) =
      (canonical γ f J hIJ).toD j := by
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk (Construction.relationIdeal γ f J hIJ)
      (DPPolynomial.X B j) -
      Ideal.Quotient.mk (Construction.relationIdeal γ f J hIJ)
        (algebraMap B (Construction.Free J) j) = 0
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Construction.span_le_relationIdeal γ f J hIJ
      (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  have hg : g.comp q = DPPolynomial.dpLift b x := by
    apply DPPolynomial.dpLift_unique
    · rfl
    · intro j
      change g (q (DPPolynomial.X B j)) = φ j
      rw [hqX]
      rfl
  have hh : h.comp q = DPPolynomial.dpLift b x := by
    apply DPPolynomial.dpLift_unique
    · exact heq.symm
    · intro j
      change h (q (DPPolynomial.X B j)) = φ j
      rw [hqX]
      exact (RingHom.congr_fun heq j).symm
  have hcomp := hg.trans hh.symm
  refine DFunLike.ext (F := DPMorphism
    (canonical γ f J hIJ).D.dividedPowers T.dividedPowers) g h ?_
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact DFunLike.congr_fun hcomp z

/-- The explicit quotient construction has the relative PD-envelope universal property. -/
theorem canonical_isUniversal
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B) (J : Ideal B)
    (hIJ : Ideal.map f I ≤ J) : IsUniversal γ f hIJ (canonical γ f J hIJ) := by
  intro T φ hbase hφ
  refine ⟨DPMorphism.mk' (Construction.lift_isDPMorphism γ f J hIJ φ hbase hφ),
    Construction.lift_comp_toRing γ f J hIJ φ hbase hφ, ?_⟩
  intro ψ hψ
  apply canonical_hom_ext γ f J hIJ
  exact hψ.trans (Construction.lift_comp_toRing γ f J hIJ φ hbase hφ).symm

end DividedPowerEnvelope

/-- For a divided-power ring `(A, I, γ)`, a ring map `f : A →+* B`, and an ideal `J`
containing `Ideal.map f I`, there exists a divided-power envelope with the universal
unique-lifting property for maps of ring-ideal pairs. -/
theorem DividedPowerEnvelope.existsUniversal
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} (γ : DividedPowers I) (f : A →+* B) (J : Ideal B)
    (hIJ : Ideal.map f I ≤ J) :
    ∃ E : DividedPowerEnvelope I γ f J hIJ,
      DividedPowerEnvelope.IsUniversal γ f hIJ E :=
  ⟨DividedPowerEnvelope.canonical γ f J hIJ,
    DividedPowerEnvelope.canonical_isUniversal γ f J hIJ⟩
