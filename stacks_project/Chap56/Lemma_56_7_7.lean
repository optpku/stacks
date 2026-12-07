module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport.PushforwardInvertible
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 56.7.7 -/
@[stacks 0FZQ] #check (AlgebraicGeometry.Scheme.Modules.section_pushforward_iso_of_support_subset :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)] [IsReduced Y],
    Nonempty (F ≅ (Scheme.Modules.pushforward s).obj
      ((Scheme.Modules.pushforward f).obj F)))

section SpecifiedComparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
  (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
  [F.IsQuasicoherent]
  (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
  [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)] [IsReduced Y]

/- The source isomorphism uses the supplied section and the specified comparison. -/
#check (section_pushforward_comparison f s hs F h_support :
  F ⟶ (Scheme.Modules.pushforward s).obj ((Scheme.Modules.pushforward f).obj F))

#check (section_pushforward_comparison_isIso f s hs F h_support :
  IsIso (section_pushforward_comparison f s hs F h_support))

#check (section_pushforward_comparison_homEquiv f s hs F h_support :
  ((Scheme.Modules.pullbackPushforwardAdjunction s).homEquiv F
      ((Scheme.Modules.pushforward f).obj F)).symm
    (section_pushforward_comparison f s hs F h_support) =
      section_pullback_comparison_inv f s hs F h_support)

#check (section_pushforward_comparison_iso_hom f s hs F h_support :
  (section_pushforward_comparison_iso f s hs F h_support).hom =
    section_pushforward_comparison f s hs F h_support)

end SpecifiedComparison

end AlgebraicGeometry.Scheme.Modules
