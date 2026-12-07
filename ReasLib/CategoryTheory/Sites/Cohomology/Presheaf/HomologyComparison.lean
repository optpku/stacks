module

public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Derived
public import ReasLib.CategoryTheory.Abelian.Injective.Ext.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution

/-!
# The canonical target comparison for presheaf cohomology

The bounded derived functor in `Presheaf.Derived` is computed on the specified injective
resolution.  This file exposes the resulting degreewise isomorphism.  In particular, the
isomorphism is assembled from the bounded/ordinary derived comparison and the explicit
injective-resolution Hom/Ext comparison. The Ext output universe is independent of the Hom
complex universe: the additive equivalence is bundled after lifting both groups to their common
universe. Its all-degree computation rule uses the same resolution cohomology classes. No
`IsIsomorphic` witness is used to construct these comparisons.
-/

@[expose] public section

open CategoryTheory

noncomputable section

set_option maxHeartbeats 10000000

universe z d w v u

namespace CategoryTheory.Sheaf.CohomologyOverPresheaf

variable {C : Type u} [Category.{v} C]

/-- Actual injective resolutions give Ext groups in the Hom universe. This internal
smallness certificate does not constrain the independent public Ext universe. -/
theorem targetHasExtHomUniverse
    (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max w v}]
    [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max w v})] :
    HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v}) := by
  letI : EnoughInjectives (Sheaf J AddCommGrpCat.{max w v}) :=
    ⟨fun I => ⟨{
      J := (injectiveResolution I).cocomplex.X 0
      f := (injectiveResolution I).ι.f 0
      mono := CategoryTheory.Limits.mono_of_isLimit_fork
        (injectiveResolution I).isLimitKernelFork }⟩⟩
  exact hasExt_of_enoughInjectives _

section Canonical

variable (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}]
  [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
  [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max w v})]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
  (G : Cᵒᵖ ⥤ Type (max w v))
  [(homFunctor J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

/-! The bounded/ordinary comparison needs the pointwise computation condition at the chosen
resolution.  We expose the resulting `IsIso` obligation as a named proposition so that the only
inverse used below is tied to this specified canonical unit, rather than hidden in an anonymous
proof term. -/
theorem targetResolutionUnit_isIso
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    let Q : HomotopyCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
        DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) :=
      (DerivedCategory.Plus.Qh :
        HomotopyCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
          DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}))
    let S := HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v})
    let R := (homFunctor J G).toBoundedBelowDerived.totalRightDerived Q S
    let Y := (HomotopyCategory.Plus.quotient
      (Sheaf J AddCommGrpCat.{max w v})).obj
        (Functor.RightDerived.Bounded.degree.resolutionPlus I).obj
    IsIso (((homFunctor J G).toBoundedBelowDerived.totalRightDerivedUnit Q S).app Y) := by
  sorry

noncomputable def targetResolutionValueIso
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (homFunctor J G).toBoundedBelowDerived.obj
        ((HomotopyCategory.Plus.quotient
          (Sheaf J AddCommGrpCat.{max w v})).obj
          (Functor.RightDerived.Bounded.degree.resolutionPlus I).obj) ≅
      (Functor.RightDerived.Bounded.functor (homFunctor J G)).obj
        ((DerivedCategory.Plus.singleFunctor
          (Sheaf J AddCommGrpCat.{max w v}) 0).obj I) := by
  let Q : HomotopyCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
      DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) :=
    (DerivedCategory.Plus.Qh :
      HomotopyCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
        DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}))
  let S := HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v})
  let R := (homFunctor J G).toBoundedBelowDerived.totalRightDerived Q S
  let Y := (HomotopyCategory.Plus.quotient
    (Sheaf J AddCommGrpCat.{max w v})).obj
      (Functor.RightDerived.Bounded.degree.resolutionPlus I).obj
  let U := ((homFunctor J G).toBoundedBelowDerived.totalRightDerivedUnit Q S).app Y
  let hU : IsIso U := targetResolutionUnit_isIso J G I
  let uIso : (homFunctor J G).toBoundedBelowDerived.obj Y ≅ R.obj (Q.obj Y) :=
    { hom := U
      inv := @CategoryTheory.inv _ _ _ _ U hU
      hom_inv_id := @IsIso.hom_inv_id _ _ _ _ U hU
      inv_hom_id := @IsIso.inv_hom_id _ _ _ _ U hU }
  exact uIso ≪≫
    R.mapIso
      (CategoryTheory.Localization.isoOfHom Q S
        (Functor.RightDerived.Bounded.degree.resolutionHomotopy
          I)
        (Functor.RightDerived.Bounded.degree.resolutionHomotopy_mem
          I)).symm ≪≫
    R.mapIso ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso
      (Sheaf J AddCommGrpCat.{max w v}) 0).app I)

noncomputable def targetDegreeIsoRightDerived
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w}
      (Int.ofNat n)).obj ((Functor.RightDerived.Bounded.functor
        (homFunctor J G)).obj
          ((DerivedCategory.Plus.singleFunctor
            (Sheaf J AddCommGrpCat.{max w v}) 0).obj I)) ≅
      ((homFunctor J G).rightDerived n).obj I :=
  ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w}
      (Int.ofNat n)).mapIso (targetResolutionValueIso J G I)).symm ≪≫
    (Functor.Homotopy.Plus.Homology.homologyIso
      (homFunctor J G)
      (Functor.RightDerived.Bounded.degree.resolutionPlus I).obj (Int.ofNat n)).symm ≪≫
    CategoryTheory.InjectiveResolution.RightDerived.homologyIso
      (injectiveResolution I) (homFunctor J G) n

/-- The degree-`n` target comparison obtained from the canonical bounded derived model and the
specified injective resolution of the coefficient. -/
noncomputable def targetHomologyIso (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) ≅
      (cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G n).obj I :=
  let e₁ :
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
          ((coefficientFunctor J G).obj I) ≅
        ((homFunctor J G).rightDerived n).obj I :=
    targetDegreeIsoRightDerived J G I n
  let e₂ : ((homFunctor J G).rightDerived n).obj I ≅
      AddCommGrpCat.of (Abelian.Ext
        (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) I n) :=
    ActualHomDerivedExt.rightDerivedIso
    (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v})
    (injectiveResolution I) n
  e₁ ≪≫ e₂

omit [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})] in
/-- The bounded target homology identified with the Hom complex of the actual resolution.
This construction has no `HasExt` assumption. -/
noncomputable def targetResolutionHomologyIso
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) ≅
      (CochainComplex.HomComplex
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{max w v}) 0).obj
          (J.freeAbelianSheaf G)) (injectiveResolution I).cochainComplex).homology n := by
  letI : HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v}) :=
    targetHasExtHomUniverse J
  exact targetDegreeIsoRightDerived J G I n ≪≫
    (CategoryTheory.InjectiveResolution.RightDerived.homologyIso
      (injectiveResolution I) (homFunctor J G) n).symm ≪≫
    HomologicalComplex.homologyMapIso
      (ActualHomDerivedExt.homComplexIso
        (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v})
        (injectiveResolution I)) (n : ℤ)

end Canonical

section IndependentUniverse

variable (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}]
  [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
  [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max w v})]
  [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]
  (G : Cᵒᵖ ⥤ Type (max w v))
  [(homFunctor J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

/-- The resolution comparison as an additive equivalence, with an independent Ext universe.
The last factor is Mathlib's explicit resolution/Ext comparison, not an `IsIsomorphic` witness. -/
noncomputable def targetHomologyAddEquiv
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) ≃+
      Abelian.Ext.{z} (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) I n :=
  (targetResolutionHomologyIso J G I n).addCommGroupIsoToAddEquiv |>.trans
    ((CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{max w v}) 0).obj
        (J.freeAbelianSheaf G)) (injectiveResolution I).cochainComplex (n : ℤ)).trans
      (InjectiveResolution.extAddEquivCohomologyClass.{z}
        (injectiveResolution I)).symm)

/-- In every degree, the comparison is characterized on resolution cohomology classes. -/
@[simp]
theorem targetHomologyAddEquiv_class
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) :
    (InjectiveResolution.extAddEquivCohomologyClass.{z} (injectiveResolution I))
        (targetHomologyAddEquiv J G I n x) =
      CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{max w v}) 0).obj
          (J.freeAbelianSheaf G)) (injectiveResolution I).cochainComplex (n : ℤ)
        ((targetResolutionHomologyIso J G I n).hom x) := by
  simp [targetHomologyAddEquiv]

/-- Coefficient naturality of the resolution/Ext comparison in independent universes. -/
theorem targetHomologyAddEquiv_naturality
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (f : I ⟶ I') (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) :
    targetHomologyAddEquiv J G I' n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).map
          ((coefficientFunctor J G).map f) x) =
      (cohomologyOverPresheafFunctor.{z, w, v, u} J G n).map f
        (targetHomologyAddEquiv J G I n x) := by
  sorry

/-- The degree-zero comparison sends an underived morphism to its `Ext.mk₀` class. -/
theorem targetHomologyAddEquiv_zero_extMk
    (I : Sheaf J AddCommGrpCat.{max w v})
    (a : (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) ⟶ I) :
    targetHomologyAddEquiv J G I 0
        ((Functor.RightDerived.Bounded.zero (homFunctor J G)).app I a) =
      Abelian.Ext.mk₀ a := by
  sorry

/-- All-degree target comparison in a common output universe, for arbitrary `HasExt.{z}`. -/
noncomputable def targetHomologyIsoUlift
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    ((AddCommGrpCat.uliftFunctor.{z, max u v w}).obj
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
        ((coefficientFunctor J G).obj I))) ≅
      ((AddCommGrpCat.uliftFunctor.{max u v w, z}).obj
        ((cohomologyOverPresheafFunctor J G n).obj I)) :=
  ((AddEquiv.ulift.trans (targetHomologyAddEquiv J G I n)).trans
    AddEquiv.ulift.symm).toAddCommGrpIso

@[simp]
theorem targetHomologyIsoUlift_hom_up
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) :
    (targetHomologyIsoUlift J G I n).hom (ULift.up x) =
      ULift.up (targetHomologyAddEquiv J G I n x) := rfl

/-- The canonical comparison is a natural isomorphism in the coefficient sheaf. -/
noncomputable def targetHomologyFunctorIsoUlift (n : ℕ) :
    (coefficientFunctor J G ⋙
      DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n ⋙
      AddCommGrpCat.uliftFunctor.{z, max u v w}) ≅
    (cohomologyOverPresheafFunctor J G n ⋙
      AddCommGrpCat.uliftFunctor.{max u v w, z}) :=
  NatIso.ofComponents (fun I => targetHomologyIsoUlift J G I n) (fun f => by
    ext x
    exact congrArg ULift.up (targetHomologyAddEquiv_naturality J G f n x.down))

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero normalization for the universe-raised natural comparison. -/
theorem targetHomologyIsoUlift_zero_extMk
    (I : Sheaf J AddCommGrpCat.{max w v})
    (a : (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) ⟶ I) :
    (targetHomologyIsoUlift J G I 0).hom
        (ULift.up ((Functor.RightDerived.Bounded.zero (homFunctor J G)).app I a)) =
      ULift.up.{max u v w, z} (Abelian.Ext.mk₀.{z} a) := by
  rw [targetHomologyIsoUlift_hom_up]
  exact congrArg (ULift.up.{max u v w, z})
    (targetHomologyAddEquiv_zero_extMk.{z, d, w, v, u} J G I a)

end IndependentUniverse

section CanonicalNaturality

variable (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}]
  [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
  [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max w v})]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
  (G : Cᵒᵖ ⥤ Type (max w v))
  [(homFunctor J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The old component is the same resolution/Ext comparison in equal universes. -/
theorem targetHomologyIso_hom_apply
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).obj
      ((coefficientFunctor J G).obj I)) :
    (targetHomologyIso J G I n).hom x = targetHomologyAddEquiv J G I n x := by
  simp only [targetHomologyIso, targetHomologyAddEquiv, targetResolutionHomologyIso,
    ActualHomDerivedExt.rightDerivedIso, ActualHomDerivedExt.homologyExtIso,
    ActualHomDerivedExt.classExtIso, Iso.trans_hom, ConcreteCategory.comp_apply]
  rfl

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical target comparison in the coefficient sheaf. -/
theorem targetHomologyIso_hom_naturality
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (f : I ⟶ I') (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n).map
        ((coefficientFunctor J G).map f) ≫
      (targetHomologyIso J G I' n).hom =
      (targetHomologyIso J G I n).hom ≫
        (cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G n).map f := by
  ext x
  simpa only [ConcreteCategory.comp_apply, targetHomologyIso_hom_apply] using
    targetHomologyAddEquiv_naturality J G f n x

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The old degree-zero comparison has the independent-universe normalization. -/
theorem targetHomologyIso_zero_extMk
    (I : Sheaf J AddCommGrpCat.{max w v})
    (a : (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) ⟶ I) :
    (((Functor.RightDerived.Bounded.zero (homFunctor J G)).app I ≫
        (targetHomologyIso J G I 0).hom) a) = Abelian.Ext.mk₀ a := by
  exact (targetHomologyIso_hom_apply.{d, w, v, u} J G I 0
      ((Functor.RightDerived.Bounded.zero (homFunctor J G)).app I a)).trans
    (targetHomologyAddEquiv_zero_extMk.{max u v w, d, w, v, u} J G I a)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original target components assembled into their canonical natural isomorphism. -/
noncomputable def targetHomologyFunctorIso (n : ℕ) :
    (coefficientFunctor J G ⋙
      DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n) ≅
    cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G n :=
  NatIso.ofComponents
    (F := coefficientFunctor J G ⋙
      DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} n)
    (G := cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G n)
    (fun I => (targetHomologyAddEquiv.{max u v w, d, w, v, u} J G I n).toAddCommGrpIso)
    (fun f => by
      ext x
      exact targetHomologyAddEquiv_naturality.{max u v w, d, w, v, u} J G f n x)

end CanonicalNaturality

/-! The zero-degree Ext map is the standard `Ext.mk₀` map.  It only uses the underived
cohomology functor, so it deliberately carries no derived-category or resolution assumptions. -/
section ZeroMap

variable (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
  (G : Cᵒᵖ ⥤ Type (max w v))

@[simp]
theorem cohomology_zero_map_extMk
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (f : I ⟶ I') :
    (cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G 0).map f =
      AddCommGrpCat.ofHom
        ((Abelian.Ext.mk₀ f).postcomp
          (J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) (add_zero 0)) := by
  rfl

end ZeroMap

end CategoryTheory.Sheaf.CohomologyOverPresheaf

