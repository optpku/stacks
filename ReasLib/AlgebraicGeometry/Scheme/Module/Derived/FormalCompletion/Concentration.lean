module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.OpenSections

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The canonical stage comparison after restricting to the open neighborhood
`W`.  The first two factors are the pseudofunctorial pullback comparison for
`(IsOpenImmersion.lift W.ι (p n) (hW n)) ≫ W.ι = p n`; the final factor is
the degree-zero map induced by the retained homotopy-limit presentation. -/
noncomputable def cohomologyToStageOnOpen
    (A : SequentialInverseSystem CommRingCat.{u}) (A_lim : LimitCone A)
    (X : Scheme.{u}) (f : X ⟶ Spec A_lim.cone.pt)
    [IsSeparated f] [Scheme.Hom.FinitePresentation f]
    (Xn : ℕ → Scheme.{u}) (p : ∀ n, Xn n ⟶ X)
    [∀ n, IsClosedImmersion (p n)]
    (ℱ : ∀ n, (Xn n).Modules) [∀ n, (ℱ n).IsFinitePresentation]
    (F : SequentialInverseSystem (Scheme.QCoh X))
    (stageIso : ∀ n, F.obj (Opposite.op n) ≅
      (Scheme.QCoh.pushforward (p n)).obj
        (⟨ℱ n, inferInstance⟩ : Scheme.QCoh (Xn n)))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (P : HomotopyLimit.Presentation
      (F ⋙ Scheme.QCoh.inclusion X ⋙
        DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)) Klim)
    (W : X.Opens)
    (hW : ∀ n, Set.range (p n).base ⊆ Set.range W.ι.base)
    (n : ℕ) :
    let K : DerivedCategory X.Modules :=
      ((@Functor.rightAdjoint _ _ _ _ (ModuleDerived.Quasicoherent.inclusion X)
        (@inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
    (Scheme.Modules.pullback (IsOpenImmersion.lift W.ι (p n) (hW n))).obj
        ((Scheme.Modules.pullback W.ι).obj
          ((DerivedCategory.homologyFunctor X.Modules (0 : ℤ)).obj K)) ⟶ ℱ n :=
  let K : DerivedCategory X.Modules :=
    ((@Functor.rightAdjoint _ _ _ _ (ModuleDerived.Quasicoherent.inclusion X)
      (@inclusionIsLeftAdjoint X
        (Scheme.Hom.compactSpace_of_finitePresentation f)
        (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
  ((Scheme.Modules.pullbackComp (IsOpenImmersion.lift W.ι (p n) (hW n)) W.ι).hom.app
      ((DerivedCategory.homologyFunctor X.Modules (0 : ℤ)).obj
        K)) ≫
    (Scheme.Modules.pullbackCongr
      (IsOpenImmersion.lift_fac W.ι (p n) (hW n))).hom.app
      ((DerivedCategory.homologyFunctor X.Modules (0 : ℤ)).obj
        K) ≫
    cohomologyToStage (p n) F (ℱ n) P n (stageIso n)
      ((@Adjunction.ofIsLeftAdjoint _ _ _ _
        (ModuleDerived.Quasicoherent.inclusion X)
        (@inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).counit.app Klim)

/-- The retained-presentation form of the concentration theorem.  In addition
to the stagewise object isomorphisms, it records that the specified canonical
comparison `cohomologyToStageOnOpen` is invertible. -/
theorem existsOpen_coheratorLimit_concentrated_finitePresentation_canonical
    (A : SequentialInverseSystem CommRingCat.{u}) (A_lim : LimitCone A)
    (h_surjective : A.Surjective) (h_kernel : A.KernelLocallyNilpotent)
    (X : Scheme.{u}) (f : X ⟶ Spec A_lim.cone.pt)
    [IsSeparated f] [Scheme.Hom.FinitePresentation f]
    (Xn : ℕ → Scheme.{u}) (p : ∀ n, Xn n ⟶ X)
    (q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n)))
    (h_pullback : ∀ n,
      IsPullback (q n) (p n) (Spec.map (A_lim.cone.stageMap n)) f)
    [∀ n, IsClosedImmersion (p n)]
    (i : ∀ n, Xn n ⟶ Xn (n + 1))
    (hiX : ∀ n, i n ≫ p (n + 1) = p n)
    (hiA : ∀ n, i n ≫ q (n + 1) = q n ≫ Spec.map (A.stepMap n))
    (ℱ : ∀ n, (Xn n).Modules) [∀ n, (ℱ n).IsFinitePresentation]
    (h_flat : ∀ n, Scheme.Modules.flatOver (ℱ n) (q n))
    [∀ n, Scheme.Modules.HasProperSupportOver (q n) (ℱ n)]
    (φ : ∀ n, (Scheme.Modules.pullback (i n)).obj (ℱ (n + 1)) ⟶ ℱ n)
    [∀ n, IsIso (φ n)]
    (F : SequentialInverseSystem (Scheme.QCoh X))
    (stageIso : ∀ n, F.obj (Opposite.op n) ≅
      (Scheme.QCoh.pushforward (p n)).obj
        (⟨ℱ n, inferInstance⟩ : Scheme.QCoh (Xn n)))
    (step_compat : ∀ n,
      (stageIso (n + 1)).inv.hom ≫ (F.stepMap n).hom ≫ (stageIso n).hom.hom =
        (Scheme.Modules.pushforward (p (n + 1))).map
            ((Scheme.Modules.pullbackPushforwardAdjunction (i n)).homEquiv _ _ (φ n)) ≫
          (Scheme.Modules.pushforwardComp (i n) (p (n + 1))).hom.app (ℱ n) ≫
          (Scheme.Modules.pushforwardCongr (hiX n)).hom.app (ℱ n))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (hKlim : HomotopyLimit.IsOf
      (F ⋙ Scheme.QCoh.inclusion X ⋙
        DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)) Klim)
    (P : HomotopyLimit.Presentation
      (F ⋙ Scheme.QCoh.inclusion X ⋙
        DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)) Klim) :
    ∃ (W : X.Opens)
        (hW : ∀ n, Set.range (p n).base ⊆ Set.range W.ι.base),
      let K : DerivedCategory X.Modules :=
        ((@Functor.rightAdjoint _ _ _ _ (ModuleDerived.Quasicoherent.inclusion X)
          (@inclusionIsLeftAdjoint X
            (Scheme.Hom.compactSpace_of_finitePresentation f)
            (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
      let G := (Scheme.Modules.pullback W.ι).obj
        ((DerivedCategory.homologyFunctor X.Modules 0).obj K)
      (∀ j : ℤ, j ≠ 0 →
          IsZero ((Scheme.Modules.pullback W.ι).obj
            ((DerivedCategory.homologyFunctor X.Modules j).obj K))) ∧
        G.IsFinitePresentation ∧
          (∀ n, Nonempty
            ((Scheme.Modules.pullback (IsOpenImmersion.lift W.ι (p n) (hW n))).obj G ≅
              ℱ n)) ∧
          (∀ n, IsIso
            (cohomologyToStageOnOpen A A_lim X f Xn p ℱ F stageIso Klim P W hW n)) := sorry

/-- The quasicoherent coreflection of the homotopy limit of a compatible formal
thickening system is concentrated in degree zero on a common open neighborhood
of all stages. Its degree-zero module is finitely presented there and pulls back
to the prescribed module on every stage. -/
theorem existsOpen_coheratorLimit_concentrated_finitePresentation
    (A : SequentialInverseSystem CommRingCat.{u}) (A_lim : LimitCone A)
    (h_surjective : A.Surjective) (h_kernel : A.KernelLocallyNilpotent)
    (X : Scheme.{u}) (f : X ⟶ Spec A_lim.cone.pt)
    [IsSeparated f] [Scheme.Hom.FinitePresentation f]
    (Xn : ℕ → Scheme.{u}) (p : ∀ n, Xn n ⟶ X)
    (q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n)))
    (h_pullback : ∀ n,
      IsPullback (q n) (p n) (Spec.map (A_lim.cone.stageMap n)) f)
    [∀ n, IsClosedImmersion (p n)]
    (i : ∀ n, Xn n ⟶ Xn (n + 1))
    (hiX : ∀ n, i n ≫ p (n + 1) = p n)
    (hiA : ∀ n, i n ≫ q (n + 1) = q n ≫ Spec.map (A.stepMap n))
    (ℱ : ∀ n, (Xn n).Modules) [∀ n, (ℱ n).IsFinitePresentation]
    (h_flat : ∀ n, Scheme.Modules.flatOver (ℱ n) (q n))
    [∀ n, Scheme.Modules.HasProperSupportOver (q n) (ℱ n)]
    (φ : ∀ n, (Scheme.Modules.pullback (i n)).obj (ℱ (n + 1)) ⟶ ℱ n)
    [∀ n, IsIso (φ n)]
    (F : SequentialInverseSystem (Scheme.QCoh X))
    (stageIso : ∀ n, F.obj (Opposite.op n) ≅
      (Scheme.QCoh.pushforward (p n)).obj
        (⟨ℱ n, inferInstance⟩ : Scheme.QCoh (Xn n)))
    (step_compat : ∀ n,
      (stageIso (n + 1)).inv.hom ≫ (F.stepMap n).hom ≫ (stageIso n).hom.hom =
        (Scheme.Modules.pushforward (p (n + 1))).map
            ((Scheme.Modules.pullbackPushforwardAdjunction (i n)).homEquiv _ _ (φ n)) ≫
          (Scheme.Modules.pushforwardComp (i n) (p (n + 1))).hom.app (ℱ n) ≫
          (Scheme.Modules.pushforwardCongr (hiX n)).hom.app (ℱ n))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (hKlim : HomotopyLimit.IsOf
      (F ⋙ Scheme.QCoh.inclusion X ⋙
        DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)) Klim) :
    ∃ (W : X.Opens)
        (hW : ∀ n, Set.range (p n).base ⊆ Set.range W.ι.base),
      let K : DerivedCategory X.Modules :=
        ((@Functor.rightAdjoint _ _ _ _ (ModuleDerived.Quasicoherent.inclusion X)
          (@inclusionIsLeftAdjoint X
            (Scheme.Hom.compactSpace_of_finitePresentation f)
            (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
      let G := (Scheme.Modules.pullback W.ι).obj
        ((DerivedCategory.homologyFunctor X.Modules 0).obj K)
      (∀ j : ℤ, j ≠ 0 →
          IsZero ((Scheme.Modules.pullback W.ι).obj
            ((DerivedCategory.homologyFunctor X.Modules j).obj K))) ∧
        G.IsFinitePresentation ∧
          ∀ n, Nonempty
            ((Scheme.Modules.pullback (IsOpenImmersion.lift W.ι (p n) (hW n))).obj G ≅
              ℱ n) := by
  rcases hKlim.nonemptyPresentation with ⟨P⟩
  rcases existsOpen_coheratorLimit_concentrated_finitePresentation_canonical
      A A_lim h_surjective h_kernel X f Xn p q h_pullback i hiX hiA ℱ h_flat φ F
      stageIso step_compat Klim hKlim P with ⟨W, hW, h⟩
  exact ⟨W, hW, h.1, h.2.1, h.2.2.1⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
