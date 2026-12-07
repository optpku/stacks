module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Boundedness
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FlatPullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Pushforward.FlatCoefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor

@[expose] public section

/-!
# Cohomology of formal-completion systems

This module records pseudo-coherence and stagewise base change for the derived
global sections of a formal-completion homotopy limit after tensoring with a
perfect complex.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.moduleDerivedPushforward.Composition

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System

/-- Tensoring the quasi-coherent coreflection of a formal-completion homotopy
limit with a perfect complex has pseudo-coherent derived global sections over
the limit ring. -/
theorem globalSectionsTensorCoheratorHomotopyLimit_isPseudoCoherent
    {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
    {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
    {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
    {i : ∀ n, Xn n ⟶ Xn (n + 1)}
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (i n).toShHom)]
    (S : FormalCompletion.System A A_lim X f Xn p q i)
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (p n).toShHom)]
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom
      ((i n).toShHom ≫ (p (n + 1)).toShHom))]
    (Ksys : SequentialInverseSystem (RingedSpace.ModuleDerived X.toRingedSpace))
    (stageIso : ∀ n, Ksys.obj (Opposite.op n) ≅
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n))
    (stageIso_naturality : ∀ n,
      Ksys.stepMap n ≫ (stageIso n).hom =
        (stageIso (n + 1)).hom ≫
          (RingedSpace.moduleDerivedPushforward (p (n + 1)).toShHom).map (S.φ n) ≫
          (iso
            (i n).toShHom (p (n + 1)).toShHom
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              (i n).toShHom (p (n + 1)).toShHom)).hom.app (S.K n) ≫
          eqToHom (congrArg
            (fun g ↦ (RingedSpace.moduleDerivedPushforward g).obj (S.K n))
            ((LocallyRingedSpace.comp_toShHom
              (i n).toLRSHom (p (n + 1)).toLRSHom).symm.trans
                ((congrArg (fun g ↦ g.toShHom)
                  (Scheme.Hom.comp_toLRSHom (i n) (p (n + 1)))).symm.trans
                    (congrArg (fun g : Xn n ⟶ X ↦ g.toShHom) (S.comp_p n))))))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (hKlim : HomotopyLimit.IsOf Ksys Klim)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E) :
    let K : DerivedCategory X.Modules :=
      ((Scheme.DerivedQCoh.inclusionCoheratorOfIsLeftAdjoint X
        (@Scheme.DerivedQCoh.inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
    let M :=
      (AlgebraicGeometry.Scheme.FlatPullbackSections.baseSections f).obj
        (@DerivedTensor.Right.obj
          X.Modules _ _ _ _ _ _ K E (Scheme.Modules.hasDerivedTensorRight X))
    DerivedCategory.IsPseudoCoherent M := sorry

/-! The following two definitions keep the comparison used in 0DID explicit.  In
particular, the map is obtained from the chosen homotopy-limit projection and
the projection-formula mate; it is not an arbitrary isomorphism selected from
an existence proposition. -/

/-- The canonical map from the tensor of a presented limit to the derived
pushforward of its `n`th tensor stage. -/
noncomputable def globalSectionsTensorCoheratorHomotopyLimit_stageComparison
    {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
    {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
    {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
    {i : ∀ n, Xn n ⟶ Xn (n + 1)}
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (i n).toShHom)]
    (S : FormalCompletion.System A A_lim X f Xn p q i)
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (p n).toShHom)]
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom
      ((i n).toShHom ≫ (p (n + 1)).toShHom))]
    (Ksys : SequentialInverseSystem (RingedSpace.ModuleDerived X.toRingedSpace))
    (stageIso : ∀ n, Ksys.obj (Opposite.op n) ≅
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (P : HomotopyLimit.Presentation Ksys Klim)
    (K : DerivedCategory X.Modules) (toLimit : K ⟶ Klim)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
      (Xn n).toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.TensorDescends (Xn n).toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.IsLocalization (Xn n).toRingedSpace]
    [∀ n, (RingedSpace.modulePullbackDerived (p n).toShHom).Monoidal]
    (T_X : @DerivedTensor.Right.Monoidal.Model
      (RingedSpace.Modules X.toRingedSpace) _ _ _ _ _ _ _)
    (T_Xn : ∀ n, @DerivedTensor.Right.Monoidal.Model
      (RingedSpace.Modules (Xn n).toRingedSpace) _ _ _ _ _ _ _)
    (n : ℕ) :
    (@DerivedTensor.Right.obj X.Modules _ _ _ _ _ _ K E
      (Scheme.Modules.hasDerivedTensorRight X)) ⟶
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj
        (@DerivedTensor.Right.obj (Xn n).Modules _ _ _ _ _ _ (S.K n)
          ((RingedSpace.modulePullbackDerived (p n).toShHom).obj E)
          (Scheme.Modules.hasDerivedTensorRight (Xn n))) :=
  by
    exact
      (DerivedTensor.Right.functor E).map
          (toLimit ≫ P.stageProjection n ≫ (stageIso n).hom) ≫
        (T_X.objIsoTensor
          ((RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n)) E).hom ≫
        RingedSpace.ModuleDerived.ProjectionFormula.leftMate
          (p n).toShHom (S.K n) E ≫
        (RingedSpace.moduleDerivedPushforward (p n).toShHom).map
          ((T_Xn n).objIsoTensor (S.K n)
            ((RingedSpace.modulePullbackDerived (p n).toShHom).obj E)).inv

/-- The canonical affine base-change map induced by
`globalSectionsTensorCoheratorHomotopyLimit_stageComparison`. -/
noncomputable def globalSectionsTensorCoheratorHomotopyLimit_baseChangeMap
    {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
    {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
    {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
    {i : ∀ n, Xn n ⟶ Xn (n + 1)}
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (i n).toShHom)]
    (S : FormalCompletion.System A A_lim X f Xn p q i)
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (p n).toShHom)]
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom
      ((i n).toShHom ≫ (p (n + 1)).toShHom))]
    (Ksys : SequentialInverseSystem (RingedSpace.ModuleDerived X.toRingedSpace))
    (stageIso : ∀ n, Ksys.obj (Opposite.op n) ≅
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (P : HomotopyLimit.Presentation Ksys Klim)
    (K : DerivedCategory X.Modules) (toLimit : K ⟶ Klim)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
      (Xn n).toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.TensorDescends (Xn n).toRingedSpace]
    [∀ n, RingedSpace.ModuleDerived.KFlat.IsLocalization (Xn n).toRingedSpace]
    [∀ n, (RingedSpace.modulePullbackDerived (p n).toShHom).Monoidal]
    (T_X : @DerivedTensor.Right.Monoidal.Model
      (RingedSpace.Modules X.toRingedSpace) _ _ _ _ _ _ _)
    (T_Xn : ∀ n, @DerivedTensor.Right.Monoidal.Model
      (RingedSpace.Modules (Xn n).toRingedSpace) _ _ _ _ _ _ _)
    (n : ℕ) :
    (ModuleCat.derivedExtensionOfScalars (A_lim.cone.stageMap n).hom).obj
        ((Scheme.FlatPullbackSections.baseSections f).obj
          (@DerivedTensor.Right.obj X.Modules _ _ _ _ _ _ K E
            (Scheme.Modules.hasDerivedTensorRight X))) ⟶
      (Scheme.FlatPullbackSections.baseSections (q n)).obj
        (@DerivedTensor.Right.obj (Xn n).Modules _ _ _ _ _ _ (S.K n)
          ((RingedSpace.modulePullbackDerived (p n).toShHom).obj E)
          (Scheme.Modules.hasDerivedTensorRight (Xn n))) :=
  AlgebraicGeometry.Scheme.DerivedQCoh.globalSectionsBaseChangeMap
    A_lim.cone.pt (A.obj (Opposite.op n)) (A_lim.cone.stageMap n)
    f (q n) (p n)
    ((Scheme.ΓSpecIso_inv_naturality_assoc
        (A_lim.cone.stageMap n) (q n).appTop).trans
      (congrArg (fun k ↦ (Scheme.ΓSpecIso A_lim.cone.pt).inv ≫ k)
        (congrArg (fun k : Xn n ⟶ Spec A_lim.cone.pt ↦ k.appTop)
          (S.isPullback n).w)))
    (globalSectionsTensorCoheratorHomotopyLimit_stageComparison
      S Ksys stageIso Klim P K toLimit E T_X T_Xn n)

/-- The strengthened 0DID statement.  It retains the old nonemptiness result
as a compatibility projection, and additionally exposes the canonical
base-change map and its commuting transition square. -/
theorem globalSectionsTensorCoheratorHomotopyLimit_canonicalBaseChange
    {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
    {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
    {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
    {i : ∀ n, Xn n ⟶ Xn (n + 1)}
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (i n).toShHom)]
    (S : FormalCompletion.System A A_lim X f Xn p q i)
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (p n).toShHom)]
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom
      ((i n).toShHom ≫ (p (n + 1)).toShHom))]
    (Ksys : SequentialInverseSystem (RingedSpace.ModuleDerived X.toRingedSpace))
    (stageIso : ∀ n, Ksys.obj (Opposite.op n) ≅
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n))
    (stageIso_naturality : ∀ n,
      Ksys.stepMap n ≫ (stageIso n).hom =
        (stageIso (n + 1)).hom ≫
          (RingedSpace.moduleDerivedPushforward (p (n + 1)).toShHom).map (S.φ n) ≫
          (iso
            (i n).toShHom (p (n + 1)).toShHom
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              (i n).toShHom (p (n + 1)).toShHom)).hom.app (S.K n) ≫
          eqToHom (congrArg
            (fun g ↦ (RingedSpace.moduleDerivedPushforward g).obj (S.K n))
            ((LocallyRingedSpace.comp_toShHom
              (i n).toLRSHom (p (n + 1)).toLRSHom).symm.trans
                ((congrArg (fun g ↦ g.toShHom)
                  (Scheme.Hom.comp_toLRSHom (i n) (p (n + 1)))).symm.trans
                    (congrArg (fun g : Xn n ⟶ X ↦ g.toShHom) (S.comp_p n))))))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (hKlim : HomotopyLimit.IsOf Ksys Klim)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E) :
    let K : DerivedCategory X.Modules :=
      ((Scheme.DerivedQCoh.inclusionCoheratorOfIsLeftAdjoint X
        (@Scheme.DerivedQCoh.inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
    let M :=
      (AlgebraicGeometry.Scheme.FlatPullbackSections.baseSections f).obj
        (@DerivedTensor.Right.obj
          X.Modules _ _ _ _ _ _ K E (Scheme.Modules.hasDerivedTensorRight X))
    let En (m : ℕ) : DerivedCategory (Xn m).Modules :=
      (RingedSpace.modulePullbackDerived (p m).toShHom).obj E
    let Mn (m : ℕ) :=
      (AlgebraicGeometry.Scheme.FlatPullbackSections.baseSections (q m)).obj
        (@DerivedTensor.Right.obj
          (Xn m).Modules _ _ _ _ _ _ (S.K m) (En m)
            (Scheme.Modules.hasDerivedTensorRight (Xn m)))
    (∀ n, Nonempty
        ((ModuleCat.derivedExtensionOfScalars (A_lim.cone.stageMap n).hom).obj M ≅
          Mn n)) ∧
      ∀ (hX : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
          X.toRingedSpace)
        (hXt : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace)
        (hXl : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace)
        (hXn : ∀ n, RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
          (Xn n).toRingedSpace)
        (hXnt : ∀ n, RingedSpace.ModuleDerived.KFlat.TensorDescends
          (Xn n).toRingedSpace)
        (hXnl : ∀ n, RingedSpace.ModuleDerived.KFlat.IsLocalization
          (Xn n).toRingedSpace)
        (hpm : ∀ n, (RingedSpace.modulePullbackDerived (p n).toShHom).Monoidal),
        letI : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
            X.toRingedSpace := hX
        letI : RingedSpace.ModuleDerived.KFlat.TensorDescends
            X.toRingedSpace := hXt
        letI : RingedSpace.ModuleDerived.KFlat.IsLocalization
            X.toRingedSpace := hXl
        letI : ∀ n, RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
            (Xn n).toRingedSpace := hXn
        letI : ∀ n, RingedSpace.ModuleDerived.KFlat.TensorDescends
            (Xn n).toRingedSpace := hXnt
        letI : ∀ n, RingedSpace.ModuleDerived.KFlat.IsLocalization
            (Xn n).toRingedSpace := hXnl
        letI : ∀ n, (RingedSpace.modulePullbackDerived
            (p n).toShHom).Monoidal := hpm
        ∀ (P : HomotopyLimit.Presentation Ksys Klim)
          (T_X : @DerivedTensor.Right.Monoidal.Model
            (RingedSpace.Modules X.toRingedSpace) _ _ _ _ _ _ _)
          (T_Xn : ∀ n, @DerivedTensor.Right.Monoidal.Model
            (RingedSpace.Modules (Xn n).toRingedSpace) _ _ _ _ _ _ _)
          (n : ℕ),
          IsIso
            (globalSectionsTensorCoheratorHomotopyLimit_baseChangeMap
              S Ksys stageIso Klim P K
              ((Scheme.DerivedQCoh.inclusionCoheratorAdjunctionOfIsLeftAdjoint X
                (@Scheme.DerivedQCoh.inclusionIsLeftAdjoint X
                  (Scheme.Hom.compactSpace_of_finitePresentation f)
                  (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).counit.app
                Klim)
              E T_X T_Xn n) ∧
          (P.stageProjection (n + 1) ≫ (stageIso (n + 1)).hom ≫
              (RingedSpace.moduleDerivedPushforward (p (n + 1)).toShHom).map
                (S.φ n) ≫
              (iso
                (i n).toShHom (p (n + 1)).toShHom
                (RingedSpace.modulePullbackDerived.compComparison_isIso
                  (i n).toShHom (p (n + 1)).toShHom)).hom.app (S.K n) ≫
              eqToHom (congrArg
                (fun g ↦ (RingedSpace.moduleDerivedPushforward g).obj (S.K n))
                ((LocallyRingedSpace.comp_toShHom
                  (i n).toLRSHom (p (n + 1)).toLRSHom).symm.trans
                    ((congrArg (fun g ↦ g.toShHom)
                      (Scheme.Hom.comp_toLRSHom (i n) (p (n + 1)))).symm.trans
                        (congrArg (fun g : Xn n ⟶ X ↦ g.toShHom)
                          (S.comp_p n))))) =
            P.stageProjection n ≫ (stageIso n).hom) := sorry

/-- Compatibility facade for the original 0DID shape.  The canonical map and
its transition square are exposed by
`globalSectionsTensorCoheratorHomotopyLimit_canonicalBaseChange`; this theorem
keeps the historical `Nonempty` result for existing callers. -/
theorem globalSectionsTensorCoheratorHomotopyLimit_nonemptyBaseChangeIso
    {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
    {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
    {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
    {i : ∀ n, Xn n ⟶ Xn (n + 1)}
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (i n).toShHom)]
    (S : FormalCompletion.System A A_lim X f Xn p q i)
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom (p n).toShHom)]
    [∀ n, HasPair (RingedSpace.opensRingedSiteHom
      ((i n).toShHom ≫ (p (n + 1)).toShHom))]
    (Ksys : SequentialInverseSystem (RingedSpace.ModuleDerived X.toRingedSpace))
    (stageIso : ∀ n, Ksys.obj (Opposite.op n) ≅
      (RingedSpace.moduleDerivedPushforward (p n).toShHom).obj (S.K n))
    (stageIso_naturality : ∀ n,
      Ksys.stepMap n ≫ (stageIso n).hom =
        (stageIso (n + 1)).hom ≫
          (RingedSpace.moduleDerivedPushforward (p (n + 1)).toShHom).map (S.φ n) ≫
          (iso
            (i n).toShHom (p (n + 1)).toShHom
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              (i n).toShHom (p (n + 1)).toShHom)).hom.app (S.K n) ≫
          eqToHom (congrArg
            (fun g ↦ (RingedSpace.moduleDerivedPushforward g).obj (S.K n))
            ((LocallyRingedSpace.comp_toShHom
              (i n).toLRSHom (p (n + 1)).toLRSHom).symm.trans
                ((congrArg (fun g ↦ g.toShHom)
                  (Scheme.Hom.comp_toLRSHom (i n) (p (n + 1)))).symm.trans
                    (congrArg (fun g : Xn n ⟶ X ↦ g.toShHom) (S.comp_p n))))))
    (Klim : RingedSpace.ModuleDerived X.toRingedSpace)
    (hKlim : HomotopyLimit.IsOf Ksys Klim)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E) (n : ℕ) :
    let K : DerivedCategory X.Modules :=
      ((Scheme.DerivedQCoh.inclusionCoheratorOfIsLeftAdjoint X
        (@Scheme.DerivedQCoh.inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj Klim).obj
    let M :=
      (AlgebraicGeometry.Scheme.FlatPullbackSections.baseSections f).obj
        (@DerivedTensor.Right.obj
          X.Modules _ _ _ _ _ _ K E (Scheme.Modules.hasDerivedTensorRight X))
    let En (m : ℕ) : DerivedCategory (Xn m).Modules :=
      (RingedSpace.modulePullbackDerived (p m).toShHom).obj E
    let Mn (m : ℕ) :=
      (AlgebraicGeometry.Scheme.FlatPullbackSections.baseSections (q m)).obj
        (@DerivedTensor.Right.obj
          (Xn m).Modules _ _ _ _ _ _ (S.K m) (En m)
            (Scheme.Modules.hasDerivedTensorRight (Xn m)))
    Nonempty
      ((ModuleCat.derivedExtensionOfScalars (A_lim.cone.stageMap n).hom).obj M ≅
        Mn n) := by
  exact
    (globalSectionsTensorCoheratorHomotopyLimit_canonicalBaseChange
      S Ksys stageIso stageIso_naturality Klim hKlim E hE).1 n

end AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System
