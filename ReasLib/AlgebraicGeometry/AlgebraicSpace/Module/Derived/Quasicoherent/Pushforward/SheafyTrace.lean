module

public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Tensor.Canonical
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Sheafy trace for derived pushforward on algebraic spaces

The morphism `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is the
internal-Hom comparison of `Rf_*` followed by `RHom(Rf_* L, ε_K)` for
the counit `ε` of a chosen adjunction `Rf_* ⊣ a` on `DerivedQCoh`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-- For the supplied lax monoidal structure on derived pushforward, the sheafy-trace morphism
`Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` in `D(𝒪_Y)`. -/
noncomputable def sheafyTrace {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [Functor.LaxMonoidal (moduleDerivedPushforward f)]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (moduleDerivedPushforward f).obj ((ihom L.obj).obj (a.obj K).obj) ⟶
      (ihom ((moduleDerivedPushforward f).obj L.obj)).obj K.obj :=
  InternalHom.comparison (moduleDerivedPushforward f) L.obj (a.obj K).obj ≫
    (ihom ((moduleDerivedPushforward f).obj L.obj)).map
      ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
        (inclusion Y).map (adj.counit.app K))

/-- The sheafy-trace morphism is the internal-Hom comparison of `Rf_*` followed by
the included counit of the chosen derived pushforward adjunction. -/
theorem sheafyTrace_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [Functor.LaxMonoidal (moduleDerivedPushforward f)]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    sheafyTrace f a adj L K =
      InternalHom.comparison (moduleDerivedPushforward f) L.obj (a.obj K).obj ≫
        (ihom ((moduleDerivedPushforward f).obj L.obj)).map
          ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
            (inclusion Y).map (adj.counit.app K)) :=
  rfl

/-- The sheafy-trace morphism formed with the lax monoidal structure induced by
the derived module pullback–pushforward adjunction. -/
noncomputable def sheafyTraceMap {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [ModuleDerived.HasDerivedAdjunction f]
    [Functor.Monoidal (ModuleDerived.pullback f)]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (moduleDerivedPushforward f).obj ((ihom L.obj).obj (a.obj K).obj) ⟶
      (ihom ((moduleDerivedPushforward f).obj L.obj)).obj K.obj :=
  @InternalHom.comparison _ _ _ _ _ _ (moduleDerivedPushforward f)
      (moduleDerivedPushforward.laxMonoidal f) L.obj (a.obj K).obj _ _ ≫
    (ihom ((moduleDerivedPushforward f).obj L.obj)).map
      ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
        (inclusion Y).map (adj.counit.app K))

/-- The distinguished sheafy trace is the adjunction-induced internal-Hom comparison
followed by postcomposition with the included quasicoherent adjunction counit. -/
theorem sheafyTraceMap_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [ModuleDerived.HasDerivedAdjunction f]
    [Functor.Monoidal (ModuleDerived.pullback f)]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    sheafyTraceMap f a adj L K =
      @InternalHom.comparison _ _ _ _ _ _ (moduleDerivedPushforward f)
          (moduleDerivedPushforward.laxMonoidal f) L.obj (a.obj K).obj _ _ ≫
        (ihom ((moduleDerivedPushforward f).obj L.obj)).map
          ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
            (inclusion Y).map (adj.counit.app K)) := rfl

/-- The characterization of the Stacks `0E57` map using the canonical derived sheaf Hom.

Uncurrying gives the projection-formula mate, followed by tensoring with the geometric
counit `Lf^* Rf_* L ⟶ L`, evaluation, and the included counit `Rf_* a(K) ⟶ K`.
All tensor and Hom functors in this characterization are the native derived owners;
no ambient monoidal or closed structure on the derived categories is assumed. -/
def IsCanonicalSheafyTrace {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y)
    (τ : (moduleDerivedPushforward f).obj
        ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj) ⟶
      (ModuleDerived.InternalHom.functor
        ((moduleDerivedPushforward f).obj L.obj)).obj K.obj) : Prop :=
  ((ModuleDerived.InternalHom.adjunction
      ((moduleDerivedPushforward f).obj L.obj)).homEquiv _ _).symm τ =
    leftMate f ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)
        ((moduleDerivedPushforward f).obj L.obj) ≫
      (moduleDerivedPushforward f).map
        ((DerivedTensor.Bifunctor.Right.isoAppOf
            ((Functor.LeftDerived.Homotopy.functor (Modules.pullback f)).obj
              ((moduleDerivedPushforward f).obj L.obj))
            (Modules.hasDerivedTensorRightCompatible X _)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).map
              ((Modules.derivedPullbackPushforwardAdjunction f).counit.app L.obj) ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf L.obj
            (Modules.hasDerivedTensorRightCompatible X L.obj)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).inv ≫
          (ModuleDerived.InternalHom.adjunction L.obj).counit.app (a.obj K).obj) ≫
      (pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
      (inclusion Y).map (adj.counit.app K)

/-- The native Stacks `0E57` trace, obtained by tensor–Hom transposition of the
projection-formula mate, geometric counit, evaluation, and quasicoherent counit.
This construction uses no chosen monoidal or closed presentation and no choice from
an existence assertion. -/
noncomputable def canonicalSheafyTraceMap {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (moduleDerivedPushforward f).obj
        ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj) ⟶
      (ModuleDerived.InternalHom.functor
        ((moduleDerivedPushforward f).obj L.obj)).obj K.obj :=
  (ModuleDerived.InternalHom.adjunction
    ((moduleDerivedPushforward f).obj L.obj)).homEquiv _ _ (
    leftMate f ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)
        ((moduleDerivedPushforward f).obj L.obj) ≫
      (moduleDerivedPushforward f).map
        ((DerivedTensor.Bifunctor.Right.isoAppOf
            ((Functor.LeftDerived.Homotopy.functor (Modules.pullback f)).obj
              ((moduleDerivedPushforward f).obj L.obj))
            (Modules.hasDerivedTensorRightCompatible X _)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).map
              ((Modules.derivedPullbackPushforwardAdjunction f).counit.app L.obj) ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf L.obj
            (Modules.hasDerivedTensorRightCompatible X L.obj)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).inv ≫
          (ModuleDerived.InternalHom.adjunction L.obj).counit.app (a.obj K).obj) ≫
      (pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
      (inclusion Y).map (adj.counit.app K))

/-- Uncurrying the native trace gives its projection-formula/evaluation/counit formula. -/
theorem canonicalSheafyTraceMap_spec {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    ((ModuleDerived.InternalHom.adjunction
      ((moduleDerivedPushforward f).obj L.obj)).homEquiv _ _).symm
        (canonicalSheafyTraceMap f a adj L K) =
    leftMate f ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)
        ((moduleDerivedPushforward f).obj L.obj) ≫
      (moduleDerivedPushforward f).map
        ((DerivedTensor.Bifunctor.Right.isoAppOf
            ((Functor.LeftDerived.Homotopy.functor (Modules.pullback f)).obj
              ((moduleDerivedPushforward f).obj L.obj))
            (Modules.hasDerivedTensorRightCompatible X _)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).map
              ((Modules.derivedPullbackPushforwardAdjunction f).counit.app L.obj) ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf L.obj
            (Modules.hasDerivedTensorRightCompatible X L.obj)
            ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj)).inv ≫
          (ModuleDerived.InternalHom.adjunction L.obj).counit.app (a.obj K).obj) ≫
      (pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
      (inclusion Y).map (adj.counit.app K) := by
  exact ((ModuleDerived.InternalHom.adjunction
    ((moduleDerivedPushforward f).obj L.obj)).homEquiv _ _).symm_apply_apply _

/-- The explicitly transposed trace has the canonical characterization. -/
theorem canonicalSheafyTraceMap_isCanonical {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    IsCanonicalSheafyTrace f a adj L K (canonicalSheafyTraceMap f a adj L K) :=
  canonicalSheafyTraceMap_spec f a adj L K

/-- The evaluation formula determines a trace uniquely. -/
theorem canonicalSheafyTraceMap_unique {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y)
    (τ : (moduleDerivedPushforward f).obj
        ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj) ⟶
      (ModuleDerived.InternalHom.functor
        ((moduleDerivedPushforward f).obj L.obj)).obj K.obj) (hτ : IsCanonicalSheafyTrace f a adj L K τ) :
    τ = canonicalSheafyTraceMap f a adj L K := by
  apply ((ModuleDerived.InternalHom.adjunction
    ((moduleDerivedPushforward f).obj L.obj)).homEquiv _ _).symm.injective
  exact hτ.trans (canonicalSheafyTraceMap_isCanonical f a adj L K).symm

/-- Stacks `0E57`: there is a unique trace on the canonical derived sheaf Hom having
its evaluation/projection-formula characterization. This statement needs no chosen
monoidal or closed structures on the derived categories. -/
theorem existsUnique_canonicalSheafyTrace {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    ∃! τ, IsCanonicalSheafyTrace f a adj L K τ := by
  exact ⟨canonicalSheafyTraceMap f a adj L K,
    canonicalSheafyTraceMap_isCanonical f a adj L K,
    fun τ hτ ↦ canonicalSheafyTraceMap_unique f a adj L K τ hτ⟩

/-- A compatible closed presentation computes the canonical `0E57` trace.

The compatibility assumptions concern the tensor functors and the pullback tensorator,
rather than the trace. In particular, an arbitrary monoidal structure on pullback does
not suffice. The Hom identifications are the unique comparisons of right adjoints. -/
theorem sheafyTraceMap_isCanonical {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [ModuleDerived.HasDerivedAdjunction f]
    [Functor.Monoidal (ModuleDerived.pullback f)]
    (tX : ∀ E : ModuleDerived X, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (tY : ∀ E : ModuleDerived Y, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (hX : ∀ {E E' : ModuleDerived X} (g : E ⟶ E') (A : ModuleDerived X),
      (g ▷ A) ≫ (tX E').hom.app A =
        (tX E).hom.app A ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E
            (Modules.hasDerivedTensorRightCompatible X E) A).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor A).map g ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E'
            (Modules.hasDerivedTensorRightCompatible X E') A).inv)
    (hpull : ∀ A B : ModuleDerived Y,
      (ModuleDerived.pullback f).map ((tY B).hom.app A) ≫
          (ModuleDerived.pullbackTensorIso f A B).hom =
        Functor.OplaxMonoidal.δ (ModuleDerived.pullback f) B A ≫
          (tX ((ModuleDerived.pullback f).obj B)).hom.app
            ((ModuleDerived.pullback f).obj A))
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    let eX := ((ModuleDerived.InternalHom.adjunction L.obj).ofNatIsoLeft
      (tX L.obj).symm).rightAdjointUniq (ihom.adjunction L.obj)
    let eY := ((ModuleDerived.InternalHom.adjunction
      ((moduleDerivedPushforward f).obj L.obj)).ofNatIsoLeft
        (tY ((moduleDerivedPushforward f).obj L.obj)).symm).rightAdjointUniq
          (ihom.adjunction ((moduleDerivedPushforward f).obj L.obj))
    IsCanonicalSheafyTrace f a adj L K
      ((moduleDerivedPushforward f).map (eX.hom.app (a.obj K).obj) ≫
        sheafyTraceMap f a adj L K ≫ eY.inv.app K.obj) := by
  sorry

/-- Transporting a compatible closed presentation gives the native `0E57` trace. -/
theorem sheafyTraceMap_eq_canonicalSheafyTraceMap {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [ModuleDerived.HasDerivedAdjunction f]
    [Functor.Monoidal (ModuleDerived.pullback f)]
    (tX : ∀ E : ModuleDerived X, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (tY : ∀ E : ModuleDerived Y, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (hX : ∀ {E E' : ModuleDerived X} (g : E ⟶ E') (A : ModuleDerived X),
      (g ▷ A) ≫ (tX E').hom.app A =
        (tX E).hom.app A ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E
            (Modules.hasDerivedTensorRightCompatible X E) A).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor A).map g ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E'
            (Modules.hasDerivedTensorRightCompatible X E') A).inv)
    (hpull : ∀ A B : ModuleDerived Y,
      (ModuleDerived.pullback f).map ((tY B).hom.app A) ≫
          (ModuleDerived.pullbackTensorIso f A B).hom =
        Functor.OplaxMonoidal.δ (ModuleDerived.pullback f) B A ≫
          (tX ((ModuleDerived.pullback f).obj B)).hom.app
            ((ModuleDerived.pullback f).obj A))
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    let eX := ((ModuleDerived.InternalHom.adjunction L.obj).ofNatIsoLeft
      (tX L.obj).symm).rightAdjointUniq (ihom.adjunction L.obj)
    let eY := ((ModuleDerived.InternalHom.adjunction
      ((moduleDerivedPushforward f).obj L.obj)).ofNatIsoLeft
        (tY ((moduleDerivedPushforward f).obj L.obj)).symm).rightAdjointUniq
          (ihom.adjunction ((moduleDerivedPushforward f).obj L.obj))
    (moduleDerivedPushforward f).map (eX.hom.app (a.obj K).obj) ≫
        sheafyTraceMap f a adj L K ≫ eY.inv.app K.obj =
      canonicalSheafyTraceMap f a adj L K := by
  exact canonicalSheafyTraceMap_unique f a adj L K _
    (sheafyTraceMap_isCanonical f tX tY hX hpull a adj L K)

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
