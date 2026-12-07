module

public import ReasLib.Topology.ConnectedComponents.Pullback

/-!
# Connected-components pullbacks

The cartesian pullback of `ConnectedComponents.mk : X → ConnectedComponents X`
along a continuous map `T → ConnectedComponents X`, using mathlib's
`Function.Pullback` with the subspace topology from `X × T`.
-/

@[expose] public section

universe u v w

namespace ConnectedComponents

variable {X : Type u} {T : Type v} [TopologicalSpace X] [TopologicalSpace T]

#check (ConnectedComponents.pullback : C(T, ConnectedComponents X) → Type (max u v))

variable {f : C(T, ConnectedComponents X)}

#check (Function.Pullback.fst : pullback f → X)

#check (Function.Pullback.snd : pullback f → T)

#check (Function.pullback_comm_sq (mk : X → ConnectedComponents X) f :
  mk ∘ (Function.Pullback.fst : pullback f → X) =
    f ∘ (Function.Pullback.snd : pullback f → T))

#check (ConnectedComponents.pullback.continuous_fst : Continuous (Function.Pullback.fst : pullback f → X))

#check (ConnectedComponents.pullback.continuous_snd : Continuous (Function.Pullback.snd : pullback f → T))

#check (ConnectedComponents.pullback.comparison :
  ∀ {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : Y → T},
    (∀ y, mk (g y) = f (p y)) → Y → pullback f)

#check (ConnectedComponents.pullback.comparison_fst :
  ∀ {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : Y → T}
    (hcomm : ∀ y, mk (g y) = f (p y)) (y : Y),
    Function.Pullback.fst (pullback.comparison hcomm y) = g y)

#check (ConnectedComponents.pullback.comparison_snd :
  ∀ {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : Y → T}
    (hcomm : ∀ y, mk (g y) = f (p y)) (y : Y),
    Function.Pullback.snd (pullback.comparison hcomm y) = p y)

#check (ConnectedComponents.pullback.isClosed :
  ∀ [SpectralSpace X], IsClosed {point : X × T | mk point.1 = f point.2})

end ConnectedComponents
