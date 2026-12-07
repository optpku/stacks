module

public import ReasLib.Algebra.Module.IdealPower.Quotient.Sequential
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Sequential
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The supported-cohomology comparison induced by the canonical exact quotient map. -/
noncomputable def adicComparison
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (i : ℤ) (n : ℕ) :
    cohomology T (ModuleCat.single0Functor.obj M) i ⟶
      cohomology T
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    ((derivedInclusion T).map
      ((derivedSections T).map
        (ModuleCat.single0Functor.map
          (ModuleCat.ofHom
            (Submodule.mkQ (I ^ n • (⊤ : Submodule A (M : Type u))))))))

/-- The supported-cohomology tower obtained from the exact ideal-power quotient system. -/
noncomputable abbrev adicTower
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A) (i : ℤ) :
    SequentialInverseSystem (ModuleCat.{u} A) :=
  supportedCohomologyTower T (Ideal.PowerQuotient.system I M) i

/-- The support comparison on an exact adic quotient points from `V(a)` to `V(J)`. -/
noncomputable def adicQuotientSupportMap
    (I a J : Ideal A) (hJ : J ≤ a) (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ) :
    cohomology (PrimeSpectrum.zeroLocus (a : Set A))
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i ⟶
      cohomology (PrimeSpectrum.zeroLocus (J : Set A))
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    (derivedSupportMap (PrimeSpectrum.zeroLocus_anti_mono_ideal hJ)
      (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))))

/-- Every exact adic quotient is supported on `V(I)`, without a finiteness hypothesis
on the module.  The statement includes the zero quotient at exponent zero. -/
theorem adicQuotient_support_subset (I : Ideal A) (M : ModuleCat.{u} A) (n : ℕ) :
    Module.support A ((Ideal.PowerQuotient.system I M).obj (op n)) ⊆
      PrimeSpectrum.zeroLocus (I : Set A) := by
  change Module.support A (M ⧸ (I ^ n • (⊤ : Submodule A M))) ⊆ _
  have hAnn : I ^ n ≤ Module.annihilator A (M ⧸ (I ^ n • (⊤ : Submodule A M))) := by
    rw [Submodule.annihilator_quotient]
    intro r hr
    exact Submodule.mem_colon.mpr fun m hm => Submodule.smul_mem_smul hr hm
  intro p hp
  change (I : Set A) ⊆ p.asIdeal
  intro r hr
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance n
    (Module.annihilator_le_of_mem_support hp (hAnn (Ideal.pow_mem_pow hr n)))

/-- The supports used in the adic comparison agree on the support of each exact quotient. -/
theorem adicQuotient_support_inter_eq (I a J : Ideal A)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (n : ℕ) :
    PrimeSpectrum.zeroLocus (J : Set A) ∩
        Module.support A ((Ideal.PowerQuotient.system I M).obj (op n)) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩
        Module.support A ((Ideal.PowerQuotient.system I M).obj (op n)) := by
  ext p
  constructor
  · rintro ⟨hpJ, hpM⟩
    have h : p ∈ PrimeSpectrum.zeroLocus (J : Set A) ∩
        PrimeSpectrum.zeroLocus (I : Set A) :=
      ⟨hpJ, adicQuotient_support_subset I M n hpM⟩
    rw [hV] at h
    exact ⟨h.1, hpM⟩
  · rintro ⟨hpa, hpM⟩
    have h : p ∈ PrimeSpectrum.zeroLocus (a : Set A) ∩
        PrimeSpectrum.zeroLocus (I : Set A) :=
      ⟨hpa, adicQuotient_support_subset I M n hpM⟩
    rw [← hV] at h
    exact ⟨h.1, hpM⟩

/-- On an adic quotient, the underived reverse support comparison is the identity on
underlying sections.  Passing to derived supported sections still requires an acyclic model. -/
def adicQuotientSectionsEquiv (I a J : Ideal A)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (n : ℕ) :
    Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (J : Set A))
        ((Ideal.PowerQuotient.system I M).obj (op n)) ≃ₗ[A]
      Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (a : Set A))
        ((Ideal.PowerQuotient.system I M).obj (op n)) :=
  Module.sectionsWithSupportInterSupportEquiv _ _ (adicQuotient_support_inter_eq I a J hV M n)

/-- The quotient support comparison is invertible when the two supports agree on `V(I)`. -/
theorem adicQuotientSupportMap_isIso
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ) :
    IsIso (adicQuotientSupportMap I a J hJ M i n) := sorry

/-- The exact exponent-zero quotient is the zero module, so all of its supported
cohomology vanishes, over any commutative ring. -/
theorem adicQuotientCohomology_isZero_at_zero
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A) (i : ℤ) :
    IsZero (cohomology T
      (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op 0))) i) := by
  have hQ : IsZero ((Ideal.PowerQuotient.system I M).obj (op 0)) := by
    change IsZero (ModuleCat.of A (M ⧸ (I ^ 0 • (⊤ : Submodule A M))))
    haveI : Subsingleton (M ⧸ (I ^ 0 • (⊤ : Submodule A M))) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact ModuleCat.isZero_of_subsingleton _
  exact ((ModuleCat.single0Functor ⋙ derivedSections T ⋙ derivedInclusion T) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map_isZero hQ

/-- When the two closed supports are equal, the reverse comparison is just transport of
the canonical quotient map.  This construction needs no invertibility assertion. -/
noncomputable def adicSupportComparisonOfEq
    (I a J : Ideal A)
    (hEq : PrimeSpectrum.zeroLocus (J : Set A) = PrimeSpectrum.zeroLocus (a : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ) :
    cohomology (PrimeSpectrum.zeroLocus (J : Set A))
        (ModuleCat.single0Functor.obj M) i ⟶
      cohomology (PrimeSpectrum.zeroLocus (a : Set A))
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i :=
  adicComparison (PrimeSpectrum.zeroLocus (J : Set A)) I M i n ≫
    eqToHom (congrArg (fun T => cohomology T
      (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i) hEq)

/-- For equal closed supports, the explicit transport recovers the quotient comparison
after changing support. -/
theorem adicSupportComparisonOfEq_comp_supportMap
    (I a J : Ideal A) (hJ : J ≤ a)
    (hEq : PrimeSpectrum.zeroLocus (J : Set A) = PrimeSpectrum.zeroLocus (a : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ) :
    adicSupportComparisonOfEq I a J hEq M i n ≫
        adicQuotientSupportMap I a J hJ M i n =
      adicComparison (PrimeSpectrum.zeroLocus (J : Set A)) I M i n := by
  dsimp only [adicSupportComparisonOfEq, adicQuotientSupportMap]
  rw [cohomology_supportMap_of_eq _ hEq.symm]
  simp

/-- The quotientwise supported comparison is zero at exponent zero and uses explicit transport
when the closed supports are equal.  The remaining case uses the inverse support map supplied
by the explicit `IsIso` hypothesis. -/
noncomputable def adicSupportComparison
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ)
    (hIso : IsIso (adicQuotientSupportMap I a J hJ M i n)) :
    cohomology (PrimeSpectrum.zeroLocus (J : Set A))
        (ModuleCat.single0Functor.obj M) i ⟶
      cohomology (PrimeSpectrum.zeroLocus (a : Set A))
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i := by
  classical
  exact if n = 0 then 0
  else
    if hEq : PrimeSpectrum.zeroLocus (J : Set A) = PrimeSpectrum.zeroLocus (a : Set A) then
      adicSupportComparisonOfEq I a J hEq M i n
    else
      adicComparison (PrimeSpectrum.zeroLocus (J : Set A)) I M i n ≫
        @CategoryTheory.inv _ _ _ _
          (adicQuotientSupportMap I a J hJ M i n)
          hIso

/-- The exponent-zero comparison is constructed as the zero morphism. -/
@[simp]
theorem adicSupportComparison_at_zero
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ)
    (hIso : IsIso (adicQuotientSupportMap I a J hJ M i 0)) :
    adicSupportComparison I a J hJ hV M i 0 hIso = 0 := by
  simp only [adicSupportComparison, ↓reduceIte]

/-- Equal closed supports use the explicit comparison, including in positive degrees. -/
theorem adicSupportComparison_eq_of_eq
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (hEq : PrimeSpectrum.zeroLocus (J : Set A) = PrimeSpectrum.zeroLocus (a : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ)
    (hIso : IsIso (adicQuotientSupportMap I a J hJ M i n)) :
    adicSupportComparison I a J hJ hV M i n hIso =
      adicSupportComparisonOfEq I a J hEq M i n := by
  classical
  by_cases hn : n = 0
  · subst n
    exact (adicQuotientCohomology_isZero_at_zero _ I M i).eq_of_tgt _ _
  · simp only [adicSupportComparison, if_neg hn, dif_pos hEq]

/-- The reverse comparison is characterized by recovering the quotient map with `J` support
after changing support back from `V(a)` to `V(J)`. -/
theorem adicSupportComparison_comp_supportMap
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ)
    (hIso : IsIso (adicQuotientSupportMap I a J hJ M i n)) :
    adicSupportComparison I a J hJ hV M i n hIso ≫ adicQuotientSupportMap I a J hJ M i n =
      adicComparison (PrimeSpectrum.zeroLocus (J : Set A)) I M i n := by
  classical
  by_cases hn : n = 0
  · subst n
    exact (adicQuotientCohomology_isZero_at_zero _ I M i).eq_of_tgt _ _
  · by_cases hEq : PrimeSpectrum.zeroLocus (J : Set A) = PrimeSpectrum.zeroLocus (a : Set A)
    · simp only [adicSupportComparison, if_neg hn, dif_pos hEq]
      exact adicSupportComparisonOfEq_comp_supportMap I a J hJ hEq M i n
    · letI := hIso
      simp only [adicSupportComparison, if_neg hn, dif_neg hEq, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]

/-- The commuting comparison triangle determines the reverse comparison uniquely. -/
theorem adicSupportComparison_unique
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ)
    (hIso : IsIso (adicQuotientSupportMap I a J hJ M i n))
    (g : cohomology (PrimeSpectrum.zeroLocus (J : Set A))
        (ModuleCat.single0Functor.obj M) i ⟶
      cohomology (PrimeSpectrum.zeroLocus (a : Set A))
        (ModuleCat.single0Functor.obj ((Ideal.PowerQuotient.system I M).obj (op n))) i)
    (hg : g ≫ adicQuotientSupportMap I a J hJ M i n =
      adicComparison (PrimeSpectrum.zeroLocus (J : Set A)) I M i n) :
    g = adicSupportComparison I a J hJ hV M i n hIso := by
  letI := hIso
  apply (cancel_mono (adicQuotientSupportMap I a J hJ M i n)).1
  rw [hg, adicSupportComparison_comp_supportMap]

/-- The quotientwise supported comparisons form a cone over the adic quotient tower. -/
noncomputable def adicSupportComparisonCone
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) :
    Cone (adicTower (PrimeSpectrum.zeroLocus (a : Set A)) I M i) where
  pt := cohomology (PrimeSpectrum.zeroLocus (J : Set A))
    (ModuleCat.single0Functor.obj M) i
  π :=
    { app := fun n ↦ adicSupportComparison I a J hJ hV M i n.unop
        (adicQuotientSupportMap_isIso I a J hJ hV M i n.unop)
      naturality := sorry }

/-- The canonical map from supported cohomology to the adic quotient limit. -/
noncomputable def adicSupportLimitComparison
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) :
    cohomology (PrimeSpectrum.zeroLocus (J : Set A))
        (ModuleCat.single0Functor.obj M) i ⟶
      limit (adicTower (PrimeSpectrum.zeroLocus (a : Set A)) I M i) :=
  limit.lift _ (adicSupportComparisonCone I a J hJ hV M i)

/-- The canonical quotientwise formula for the supported limit comparison. -/
theorem adicSupportLimitComparison_π
    [IsNoetherianRing A] (I a J : Ideal A) (hJ : J ≤ a)
    (hV : PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (a : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A))
    (M : ModuleCat.{u} A) (i : ℤ) (n : ℕ) :
    adicSupportLimitComparison I a J hJ hV M i ≫
        limit.π (adicTower (PrimeSpectrum.zeroLocus (a : Set A)) I M i) (op n) =
      adicSupportComparison I a J hJ hV M i n
        (adicQuotientSupportMap_isIso I a J hJ hV M i n) := by
  exact limit.lift_π (adicSupportComparisonCone I a J hJ hV M i) (op n)

/-- The supported-cohomology comparison induced by the quotient of two adic stages. -/
noncomputable def adicTailComparison
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (m : ℕ) (i : ℤ) (n : ℕ) :
    cohomology T
        (ModuleCat.single0Functor.obj (Ideal.PowerSubmodule.stageObj I M m)) i ⟶
      cohomology T
        (ModuleCat.single0Functor.obj
          ((Ideal.PowerSubmodule.quotientSystem I M m).obj (op n))) i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    ((derivedInclusion T).map
      ((derivedSections T).map
        (ModuleCat.single0Functor.map
          (Ideal.PowerSubmodule.quotientMap I M m n))))

/-- The supported-cohomology tower of fixed-numerator adic quotients. -/
noncomputable abbrev adicTailTower
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (m : ℕ) (i : ℤ) : SequentialInverseSystem (ModuleCat.{u} A) :=
  supportedCohomologyTower T (Ideal.PowerSubmodule.quotientSystem I M m) i

/-- The cone of supported-cohomology comparisons for the exact quotient tower. -/
noncomputable def adicComparisonCone
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (i : ℤ) : Cone (adicTower T I M i) where
  pt := cohomology T (ModuleCat.single0Functor.obj M) i
  π :=
    { app := fun n ↦ adicComparison T I M i n.unop
      naturality := sorry }

/-- The canonical map from supported cohomology to the limit of the exact quotient tower. -/
noncomputable def adicLimitComparison
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (i : ℤ) :
    cohomology T (ModuleCat.single0Functor.obj M) i ⟶ limit (adicTower T I M i) :=
  limit.lift _ (adicComparisonCone T I M i)

/-- The projection formula for the exact quotient limit comparison. -/
theorem adicLimitComparison_π
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (i : ℤ) (n : ℕ) :
    adicLimitComparison T I M i ≫ limit.π (adicTower T I M i) (op n) =
      adicComparison T I M i n := sorry

/-- The cone of supported-cohomology comparisons for a fixed-numerator quotient tower. -/
noncomputable def adicTailComparisonCone
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (m : ℕ) (i : ℤ) : Cone (adicTailTower T I M m i) where
  pt := cohomology T
      (ModuleCat.single0Functor.obj (Ideal.PowerSubmodule.stageObj I M m)) i
  π :=
    { app := fun n ↦ adicTailComparison T I M m i n.unop
      naturality := sorry }

/-- The canonical map from supported cohomology of an adic stage to its quotient limit. -/
noncomputable def adicTailLimitComparison
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (m : ℕ) (i : ℤ) :
    cohomology T
        (ModuleCat.single0Functor.obj (Ideal.PowerSubmodule.stageObj I M m)) i ⟶
      limit (adicTailTower T I M m i) :=
  limit.lift _ (adicTailComparisonCone T I M m i)

/-- The projection formula for a fixed-numerator quotient limit comparison. -/
theorem adicTailLimitComparison_π
    (T : Set (PrimeSpectrum A)) (I : Ideal A) (M : ModuleCat.{u} A)
    (m : ℕ) (i : ℤ) (n : ℕ) :
    adicTailLimitComparison T I M m i ≫
        limit.π (adicTailTower T I M m i) (op n) =
      adicTailComparison T I M m i n := sorry

end CategoryTheory.ModuleCat.SupportedOn
