module

public import ReasLib.CategoryTheory.Sites.Family.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Fpqc
import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.FullyFaithful

/-!
# Full faithfulness of pullback along fiberwise fpqc refinements

A same-base refinement of fixed-target scheme families induces a fully faithful pullback
functor on descent data when every fiber is an fpqc covering family.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}

variable (φ : SemiRepresentableFamily.Over.Hom
  (SemiRepresentableFamily.Over.map (Over.map (𝟙 S)) 𝒰) 𝒱)

/-- The fiber cover, with its tautological lift to the indexed source component.
The equality of indices is eliminated, rather than selecting a component. -/
def fiberLocalCover : LocalCover.{u, v, w, v} φ where
  cover j := φ.fiber j
  index _ k := k.1
  lift j k := by
    rcases k with ⟨i, h⟩
    cases h
    exact 𝟙 _
  w j k := by
    rcases k with ⟨i, h⟩
    cases h
    change (𝟙 (𝒰.obj i).left) ≫ (𝒰.obj i).hom =
      (φ.f i).left ≫ (𝒱.obj (φ.α i)).hom
    simpa only [Category.id_comp, Category.comp_id] using
      (SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i).symm

variable {D E : DescentData (fun j ↦ (𝒱.obj j).left) (fun j ↦ (𝒱.obj j).hom)}

/-- Descend a morphism component by component along the fpqc fiber covers. -/
def preimageOfFpqcFibers
    (hfpqc : ∀ j : 𝒱.index, Scheme.FpqcCovering (φ.fiber j).obj)
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) : D ⟶ E :=
  preimageOfLocalCover φ (fiberLocalCover φ) hfpqc ψ

/-- Local components of the fiberwise preimage are the supplied components. -/
theorem preimageOfFpqcFibers_hom
    (hfpqc : ∀ j : 𝒱.index, Scheme.FpqcCovering (φ.fiber j).obj)
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) (i : 𝒰.index) :
    (Over.pullback (φ.f i).left).map ((preimageOfFpqcFibers φ hfpqc ψ).hom (φ.α i)) =
      ψ.hom i := by
  exact congrArg (fun η ↦ η.hom i)
    (map_preimageOfLocalCover φ (fiberLocalCover φ) hfpqc ψ)

/-- Pullback of scheme descent data along a same-base family refinement is fully faithful
when the fiber over every target component is an fpqc covering family. -/
theorem fullyFaithfulOfFpqcFibers
    (hfpqc : ∀ j : 𝒱.index, Scheme.FpqcCovering (φ.fiber j).obj) :
    Nonempty (functorOfHom φ).FullyFaithful :=
  ⟨fullyFaithfulOfLocalCover φ (fiberLocalCover φ) hfpqc⟩

/-- Descend a refinement morphism using the source cover base changed to every target
component. No effectiveness of either original descent datum is assumed. -/
def preimageOfFpqcRefinement (h𝒰 : Scheme.FpqcCovering 𝒰.obj)
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) : D ⟶ E :=
  preimageOfLocalCover φ (baseChangeLocalCover φ) (baseChangeLocalCover_fpqc φ h𝒰) ψ

/-- On the base-changed source cover, the target component is the explicitly transported
local morphism. This is the factorization law of the fpqc amalgamation. -/
@[reassoc] theorem preimageOfFpqcRefinement_fac (h𝒰 : Scheme.FpqcCovering 𝒰.obj)
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E)
    (j : 𝒱.index) (i : 𝒰.index) :
    pullback.fst (D.obj j).hom (pullback.fst (𝒱.obj j).hom (𝒰.obj i).hom) ≫
        ((preimageOfFpqcRefinement φ h𝒰 ψ).hom j).left =
      (localPreimage φ ψ j (pullback.fst (𝒱.obj j).hom (𝒰.obj i).hom) i
        (pullback.snd (𝒱.obj j).hom (𝒰.obj i).hom) (pullback.condition.symm)).left ≫
        pullback.fst (E.obj j).hom (pullback.fst (𝒱.obj j).hom (𝒰.obj i).hom) :=
  preimageComponent_fac φ (baseChangeLocalCover φ) (baseChangeLocalCover_fpqc φ h𝒰) ψ j i

/-- The refinement preimage recovers every supplied source component. -/
theorem preimageOfFpqcRefinement_hom (h𝒰 : Scheme.FpqcCovering 𝒰.obj)
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) (i : 𝒰.index) :
    (Over.pullback (φ.f i).left).map ((preimageOfFpqcRefinement φ h𝒰 ψ).hom (φ.α i)) =
      ψ.hom i := by
  exact congrArg (fun η ↦ η.hom i)
    (map_preimageOfLocalCover φ (baseChangeLocalCover φ) (baseChangeLocalCover_fpqc φ h𝒰) ψ)

/-- Pullback of scheme descent data along a refinement between fpqc covering families is
fully faithful. In fact, only the source family needs to be fpqc-covering. -/
theorem fullyFaithfulOfFpqcRefinement
    (h𝒰 : Scheme.FpqcCovering 𝒰.obj) (h𝒱 : Scheme.FpqcCovering 𝒱.obj) :
    Nonempty (functorOfHom φ).FullyFaithful :=
  ⟨fullyFaithfulOfLocalCover φ (baseChangeLocalCover φ) (baseChangeLocalCover_fpqc φ h𝒰)⟩

end AlgebraicGeometry.Scheme.DescentData.Pullback
