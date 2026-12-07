module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right derived tensor adjunctions from bundled right internal Hom

The explicit tensor-model or counit owner transports the pointwise adjunctions;
parameter maps of the generated bifunctor are their canonical left mates.
@stack 064M
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
noncomputable section
universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]
variable [MonoidalCategory (DerivedCategory C)]

namespace Parametrized

/-- Stacks 064M: transport a bundled right internal-Hom owner to canonical fixed-right derivation
through an explicit ambient model family.  Parameter maps between the transported left adjoints
are generated canonically as mates below. -/
@[stacks 064M "fixed-right derived adjunction from a parametrized owner"]
noncomputable def adjunction
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ⊣ H.hom.obj (Opposite.op E) :=
  (H.adj₂.adj E).ofNatIsoLeft
    (DerivedTensor.Right.Monoidal.Model.functorIsoTensorRight M E).symm

/-- Stacks 064M: the fixed-right derived Hom equivalence supplied by bundled internal-Hom and
explicit tensor-model owners. -/
@[stacks 064M "fixed-right derived Hom equivalence from a parametrized owner"]
noncomputable abbrev homEquiv
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E K N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    ((DerivedTensor.Right.functor E).obj K ⟶ N) ≃
      (K ⟶ (H.hom.obj (Opposite.op E)).obj N) :=
  (adjunction H M E).homEquiv K N

/-- Stacks 064M: the inverse fixed-right derived Hom equivalence supplied by bundled
internal-Hom and explicit tensor-model owners. -/
@[stacks 064M "fixed-right derived uncurrying equivalence from a parametrized owner"]
noncomputable abbrev uncurryEquiv
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E K N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    (K ⟶ (H.hom.obj (Opposite.op E)).obj N) ≃
      ((DerivedTensor.Right.functor E).obj K ⟶ N) :=
  (homEquiv H M E K N).symm

namespace Generated

/-!
The model family above is pointwise in the right factor.  Its pointwise adjunctions nevertheless
determine canonical parameter maps by taking left mates of the maps of `H.hom`.  The following
owner records exactly that generated functoriality.  It is intentionally not identified with an
independently chosen derived tensor bifunctor.
-/

/-- Stacks 064M: the two-variable functor generated from the fixed-right derived tensor functors
and their pointwise adjunctions to a chosen right internal Hom.  Its maps in the right factor are
the canonical left mates of the parameter maps of `H.hom`. -/
@[stacks 064M "generated two-variable fixed-right derived tensor"]
noncomputable abbrev functor
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] :
    DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C :=
  ParametrizedAdjunction.leftAdjointFunctor H.hom
    (fun E => Parametrized.adjunction H M E)

/-- Stacks 064M: the generated bifunctor specializes at `E` to the canonical fixed-right total
derived tensor functor. -/
@[simp, stacks 064M "generated fixed-right derived tensor specialization"]
theorem functor_obj
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] (E : DerivedCategory C) :
    (functor H M).obj E = DerivedTensor.Right.functor E := rfl

/-- Stacks 064M: maps in the right factor of the generated derived tensor functor are the
canonical left mates of the parameter maps of the chosen right internal Hom. -/
@[simp, stacks 064M "generated fixed-right derived tensor parameter map"]
theorem functor_map
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] {E₁ E₂ : DerivedCategory C}
    (f : E₁ ⟶ E₂) :
    (functor H M).map f =
      ParametrizedAdjunction.leftAdjointMap H.hom
        (fun E => Parametrized.adjunction H M E) f := rfl

/- The following two forms keep the mate calculus at the derived right-tensor level, so a
downstream statement need not reconstruct the generic `T` family by hand. -/

/-- Stacks 064M: the generated right-factor map satisfies the Hom-equivalence naturality for the
pointwise fixed-right derived adjunctions. -/
@[reassoc, stacks 064M "generated fixed-right mate naturality"]
theorem functor_map_homEquiv_naturality
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] {E₁ E₂ : DerivedCategory C}
    (f : E₁ ⟶ E₂) {K N : DerivedCategory C}
    (g : (DerivedTensor.Right.functor E₂).obj K ⟶ N) :
    (Parametrized.adjunction H M E₁).homEquiv K N
        (((functor H M).map f).app K ≫ g) =
      (Parametrized.adjunction H M E₂).homEquiv K N g ≫
        (H.hom.map f.op).app N :=
  ParametrizedAdjunction.leftAdjointMap_homEquiv_naturality
    H.hom (fun E ↦ Parametrized.adjunction H M E) f g

/-- Stacks 064M: the inverse transpose form of naturality for a generated right-factor map. -/
@[reassoc, stacks 064M "generated fixed-right inverse mate naturality"]
theorem functor_map_homEquiv_symm
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] {E₁ E₂ : DerivedCategory C}
    (f : E₁ ⟶ E₂) {K N : DerivedCategory C}
    (g : K ⟶ (H.hom.obj (Opposite.op E₂)).obj N) :
    ((functor H M).map f).app K ≫
        ((Parametrized.adjunction H M E₂).homEquiv K N).symm g =
      ((Parametrized.adjunction H M E₁).homEquiv K N).symm
        (g ≫ (H.hom.map f.op).app N) :=
  ParametrizedAdjunction.leftAdjointMap_homEquiv_symm
    H.hom (fun E ↦ Parametrized.adjunction H M E) f g

/-- Stacks 064M: the genuine parametrized adjunction generated from the pointwise fixed-right
derived tensor adjunctions.  Its left functor is `functor H M`, including the mate-defined maps
in the right factor. -/
@[stacks 064M "generated parametrized fixed-right derived tensor adjunction"]
noncomputable abbrev adj₂
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] :
    functor H M ⊣₂ H.hom :=
  ParametrizedAdjunction.ofPointwiseLeftAdjoints H.hom
    (fun E => Parametrized.adjunction H M E)

/-- Stacks 064M: the component at `E` of the generated parametrized adjunction is the original
pointwise fixed-right derived tensor adjunction. -/
@[simp, stacks 064M "generated parametrized fixed-right adjunction component"]
theorem adj₂_adj
    (H : RightInternalHom (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] (E : DerivedCategory C) :
    (adj₂ H M).adj E = Parametrized.adjunction H M E := rfl

end Generated

namespace Counit

/-- Stacks 064M: transport a bundled right internal-Hom owner to fixed-right derivation from an
explicit counit and its universal-property law. -/
@[stacks 064M "fixed-right derived adjunction from parametrized and counit data"]
noncomputable def adjunction
    (H : RightInternalHom (DerivedCategory C)) (E : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ⊣ H.hom.obj (Opposite.op E) :=
  (H.adj₂.adj E).ofNatIsoLeft
    (DerivedTensor.Right.Monoidal.functorIsoTensorRightOf E ε h).symm

/-- Stacks 064M: the fixed-right Hom equivalence supplied by bundled internal-Hom and explicit
counit owners. -/
@[stacks 064M "fixed-right derived Hom equivalence from parametrized and counit data"]
noncomputable abbrev homEquiv
    (H : RightInternalHom (DerivedCategory C)) (E K N : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
    ((DerivedTensor.Right.functor E).obj K ⟶ N) ≃
      (K ⟶ (H.hom.obj (Opposite.op E)).obj N) :=
  (adjunction H E ε h).homEquiv K N

/-- Stacks 064M: the inverse fixed-right Hom equivalence supplied by bundled internal-Hom and
explicit counit owners. -/
@[stacks 064M "fixed-right derived uncurrying equivalence from parametrized and counit data"]
noncomputable abbrev uncurryEquiv
    (H : RightInternalHom (DerivedCategory C)) (E K N : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
    (K ⟶ (H.hom.obj (Opposite.op E)).obj N) ≃
      ((DerivedTensor.Right.functor E).obj K ⟶ N) :=
  (homEquiv H E K N ε h).symm

end Counit

end Parametrized

end CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed
