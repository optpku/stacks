module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisFiber

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- Over a field, a family covers exactly when it is jointly surjective on the
geometric fibers of a specified separably closed point. -/
theorem pointSmallEtale_ofArrows_mem_field_iff
    (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of K))
    {W : Scheme.Etale (Spec (.of K))} {ι : Type v}
    {Z : ι → Scheme.Etale (Spec (.of K))} (f : ∀ i, Z i ⟶ W) :
    Sieve.ofArrows Z f ∈ smallEtaleTopology (Spec (.of K)) W ↔
      (⋃ i, Set.range ((Scheme.pointSmallEtale s).fiber.map (f i))) = Set.univ := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  constructor
  · intro hcover
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.left (default : Spec (.of Ω)) ∈ ⋃ i, Set.range (f i).left := by
      rw [hcover]
      exact Set.mem_univ _
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
    letI : Etale (f i).left := inferInstance
    obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
      (f i).left x.left y hy
    let p : (Scheme.pointSmallEtale s).fiber.obj (Z i) :=
      Over.homMk l (by
        change l ≫ (Z i).hom = s
        have hb : (f i).left ≫ W.hom = (Z i).hom :=
          Over.w ((Etale.forget (Spec (.of K))).map (f i))
        have hxbase : x.left ≫ W.hom = s := Over.w x
        have hz : (l ≫ (f i).left) ≫ W.hom = l ≫ (Z i).hom :=
          (Category.assoc l (f i).left W.hom).trans (congrArg (fun r ↦ l ≫ r) hb)
        have hs : (l ≫ (f i).left) ≫ W.hom = s :=
          (congrArg (fun r ↦ r ≫ W.hom) hl).trans hxbase
        exact hz.symm.trans hs)
    apply Set.mem_iUnion.mpr
    refine ⟨i, p, ?_⟩
    apply Over.OverMorphism.ext
    exact hl
  · intro hfiber
    apply Set.eq_univ_of_forall
    intro z
    letI : Etale W.hom := W.prop
    obtain ⟨l, hl, hlz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom s z
      (Subsingleton.elim (α := Spec (.of K)) _ _)
    let x : (Scheme.pointSmallEtale s).fiber.obj W := Over.homMk l hl
    have hx : x ∈ ⋃ i, Set.range ((Scheme.pointSmallEtale s).fiber.map (f i)) := by
      rw [hfiber]
      exact Set.mem_univ _
    obtain ⟨i, p, hp⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i, p.left (default : Spec (.of Ω)), ?_⟩
    have he := congrArg
      (fun q : (Scheme.pointSmallEtale s).fiber.obj W ↦ q.left (default : Spec (.of Ω))) hp
    exact he.trans hlz

/-- A sieve over a field covers if every specified geometric lift has a refinement in it. -/
theorem pointSmallEtale_sieve_mem_field
    (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of K))
    {U : Scheme.Etale (Spec (.of K))} (S : Sieve U)
    (h : ∀ x : (Scheme.pointSmallEtale s).fiber.obj U,
      ∃ (V : Scheme.Etale (Spec (.of K))) (f : V ⟶ U) (_ : S f)
        (y : (Scheme.pointSmallEtale s).fiber.obj V),
        (Scheme.pointSmallEtale s).fiber.map f y = x) :
    S ∈ smallEtaleTopology (Spec (.of K)) U := by
  rw [← Sieve.ofArrows_category S, pointSmallEtale_ofArrows_mem_field_iff K Ω s]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨V, f, hf, y, hy⟩ := h x
  apply Set.mem_iUnion.mpr
  exact ⟨⟨Over.mk f, hf⟩, y, hy⟩

/-- A family of morphisms of étale schemes over a field is covering for the small étale
topology if and only if its maps on geometric fibers over a separable closure are jointly
surjective as maps of discrete continuous Galois sets. -/
theorem galoisFiber_ofArrows_mem_smallEtaleTopology_iff
    {K Ksep : Type u} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    {W : Scheme.Etale (Spec (.of K))} {ι : Type v}
    {Z : ι → Scheme.Etale (Spec (.of K))} (f : ∀ i, Z i ⟶ W) :
    Sieve.ofArrows Z f ∈ smallEtaleTopology (Spec (.of K)) W ↔
      (⋃ i, Set.range
        ((forget₂ (DiscreteContAction TopCat Gal(Ksep / K)) TopCat).map
          ((galoisFiber K Ksep).map (f i)))) = Set.univ := by
  letI : IsSepClosed Ksep := IsSepClosure.sep_closed K
  let s : Spec (.of Ksep) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ksep))
  change Sieve.ofArrows Z f ∈ smallEtaleTopology (Spec (.of K)) W ↔
    (⋃ i, Set.range ((Scheme.pointSmallEtale s).fiber.map (f i))) = Set.univ
  exact pointSmallEtale_ofArrows_mem_field_iff K Ksep s f

end AlgebraicGeometry.Scheme.Etale
