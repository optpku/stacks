module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Constructible

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

namespace AlgebraicGeometry.Scheme.Limit

/-- A constructible set avoided by the limit is avoided at a stage. Only the
distinguished stage needs to be quasi-compact. The proof reduces finite
Boolean combinations to inclusions of quasi-compact opens. -/
theorem exists_transition_avoids_of_isConstructible
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : J) [CompactSpace (D.obj i)] (E : Set (D.obj i))
    (hE : IsConstructible E) (hlimit : ∀ x : c.pt, c.π.app i x ∉ E) :
    ∃ (j : J) (f : j ⟶ i), ∀ x : D.obj j, D.map f x ∉ E := by
  classical
  suffices H : ∀ E : Set (D.obj i), IsConstructible E →
      (∀ x : c.pt, c.π.app i x ∉ E) →
        ∃ (j : J) (f : j ⟶ i), ∀ x : D.obj j, D.map f x ∉ E from
    H E hE hlimit
  intro E hE
  induction E, hE using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro H
    have Hle : c.π.app i ⁻¹ᵁ ⟨U, hU.1⟩ ≤ c.π.app i ⁻¹ᵁ ⟨V, hV.1⟩ := by
      intro x hx
      by_contra hxV
      exact H x ⟨hx, hxV⟩
    obtain ⟨j, f, hf⟩ := exists_map_preimage_le_map_preimage D c hc hU.2.isCompact Hle
    exact ⟨j, f, fun x hx ↦ hx.2 (hf hx.1)⟩
  | sup s hs t ht ihs iht =>
    intro H
    obtain ⟨j, f, hf⟩ := ihs (fun x hx ↦ H x (Or.inl hx))
    obtain ⟨k, g, hg⟩ := iht (fun x hx ↦ H x (Or.inr hx))
    obtain ⟨l, a, b, hab⟩ := IsCofiltered.cospan f g
    refine ⟨l, a ≫ f, fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact hf (D.map a x) (by simpa only [Functor.map_comp, Scheme.Hom.comp_apply] using hx)
    · rw [hab] at hx
      exact hg (D.map b x) (by simpa only [Functor.map_comp, Scheme.Hom.comp_apply] using hx)

/-- If a locally constructible subset at one stage of a directed inverse system contains the
image of the limit, then it contains every transition image from all sufficiently large stages. -/
theorem exists_eventually_transition_mapsTo_of_isLocallyConstructible
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j j' : I} (hjj' : j ≤ j'), IsAffineHom (D.map (homOfLE hjj'))]
    (hc : IsLimit c) (i : I) (E : Set (D.obj i))
    (hE : IsLocallyConstructible E)
    (hlimit : Set.MapsTo (c.π.app i) Set.univ E) :
    ∃ (i₀ : I) (hii₀ : i ≤ i₀), ∀ ⦃i' : I⦄, (hi₀i' : i₀ ≤ i') →
      Set.MapsTo
        (D.map (homOfLE (show OrderDual.toDual i' ≤ OrderDual.toDual i from
          (show i ≤ i' from le_trans hii₀ hi₀i'))))
        Set.univ E := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  obtain ⟨j, f, hf⟩ := exists_transition_avoids_of_isConstructible D c hc i Eᶜ
    hE.isConstructible.compl (fun x hx ↦ hx (hlimit (Set.mem_univ x)))
  have hij : i ≤ j := leOfHom f
  refine ⟨j, hij, fun {k} hjk x _ ↦ ?_⟩
  have h := hf (D.map (homOfLE hjk) x)
  have hf' : D.map (homOfLE (show OrderDual.toDual k ≤ OrderDual.toDual i from
      hij.trans hjk)) = D.map (homOfLE hjk) ≫ D.map f := by
    rw [← D.map_comp]
    congr 1
  rw [hf']
  exact Classical.not_not.mp h

end AlgebraicGeometry.Scheme.Limit
