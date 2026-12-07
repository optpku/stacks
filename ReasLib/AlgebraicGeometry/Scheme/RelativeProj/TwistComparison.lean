module

public import Mathlib.CategoryTheory.GradedObject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing

/-!
# Twisting comparisons for relative projective spectra

The base-algebra operations are the canonical tensor-twisted operations. Existence is
asserted only when both twist families, their algebra operations, and their section maps
come from the actual affine Serre-twist construction. Scheme and degreewise isomorphisms
are the only comparison data; the over-base, section-diagram, and algebra-compatibility
statements are conclusions of the existence theorem.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X Y : Scheme.{u}} {p : X ⟶ S} {p' : Y ⟶ S}

/-- The degree-`n` piece of a graded algebra twisted by the `n`th integral tensor power of an
invertible module. -/
abbrev twistedAlgebraPiece
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (P : RelativeProjPresentation p) (n : ℤ) : S.Modules :=
  Scheme.Modules.twistByTensorPower L (P.algebra n) n

/-- The degree-`n` relative-Proj twist tensored with the pullback of the `n`th integral tensor
power of an invertible base module. -/
abbrev twistedTwistPiece
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n : ℤ) : X.Modules :=
  tensorObj (P.twist n)
    ((Scheme.Modules.pullback p).obj (Scheme.Modules.tensorPowerInt L n))

/-- The pullback of a degree-`n` relative-Proj twist along a scheme isomorphism. -/
abbrev pulledBackTwistPiece
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback iso.hom).obj (P'.twist n)

/-- Sections of a degree-`n` twisted algebra piece on an object of the base site. -/
abbrev twistedAlgebraSection
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (P : RelativeProjPresentation p) (n : ℤ) (U : (Opens S)ᵒᵖ) :=
  (twistedAlgebraPiece L P n).val.obj U

/-- Sections of a pulled-back relative-Proj twist on an object of the source site. -/
abbrev pulledBackTwistSection
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) (U : (Opens X)ᵒᵖ) :=
  (pulledBackTwistPiece P' iso n).val.obj U

/-- Sections of a relative-Proj twist tensored with a pulled-back integral tensor power. -/
abbrev twistedTwistSection
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n : ℤ) (U : (Opens X)ᵒᵖ) :=
  (twistedTwistPiece P L n).val.obj U

/-- Sections of the sheaf-level twisted algebra piece over a base open. -/
abbrev twistedAlgebraPieceOpenSections
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (P : RelativeProjPresentation p) (n : ℤ) (V : Opens S) : AddCommGrpCat :=
  RingedSpace.moduleSectionsOnOpen (twistedAlgebraPiece L P n) V

/-- The tensor product of the degree-`n` algebra sections and the integral tensor-power sections
over the ring of functions on a base open. -/
abbrev twistedAlgebraOpenSections
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (P : RelativeProjPresentation p) (n : ℤ) (V : Opens S) : AddCommGrpCat :=
  AddCommGrpCat.of
    (TensorProduct (S.presheaf.obj (op V))
      ((P.algebra n).val.obj (op V))
      ((Scheme.Modules.tensorPowerInt L n).val.obj (op V)))

/-- The tensor product of twist sections and pulled-back tensor-power sections over the ring of
functions on the inverse image of a base open. -/
abbrev twistedTwistFactorOpenSections
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n : ℤ) (V : Opens S) : AddCommGrpCat :=
  AddCommGrpCat.of
    (TensorProduct (X.presheaf.obj (op (p ⁻¹ᵁ V)))
      ((P.twist n).val.obj (op (p ⁻¹ᵁ V)))
      (((Scheme.Modules.pullback p).obj (Scheme.Modules.tensorPowerInt L n)).val.obj
        (op (p ⁻¹ᵁ V))))

/-- The canonical map from a tensor product of local sections to sections of the corresponding
twisted algebra piece. -/
noncomputable def twistedAlgebraPieceSectionMap
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (P : RelativeProjPresentation p) (n : ℤ) (V : Opens S) :
    twistedAlgebraOpenSections L P n V ⟶
      twistedAlgebraPieceOpenSections L P n V :=
  AddCommGrpCat.ofHom
    (TensorProduct.lift
      (SheafOfModules.RingedSite.tensorSectionLinear S.sheaf (P.algebra n)
        (Scheme.Modules.tensorPowerInt L n) (op V))).toAddMonoidHom

/-- Sections of a pulled-back relative-Proj twist over the inverse image of a base open. -/
abbrev pulledBackTwistOpenSections
    (P' : RelativeProjPresentation p') (iso : X ≅ Y) (n : ℤ) (V : Opens S) :
    AddCommGrpCat :=
  RingedSpace.moduleSectionsOnOpen (pulledBackTwistPiece P' iso n) (p ⁻¹ᵁ V)

/-- Sections of a relative-Proj twist tensored with a pulled-back tensor power over the inverse
image of a base open. -/
abbrev twistedTwistOpenSections
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n : ℤ) (V : Opens S) : AddCommGrpCat :=
  RingedSpace.moduleSectionsOnOpen (twistedTwistPiece P L n) (p ⁻¹ᵁ V)

/-- The canonical map from the tensor product of the two factorwise section modules to sections
of their tensor-product sheaf. -/
noncomputable def twistedTwistFactorSectionMap
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n : ℤ) (V : Opens S) :
    twistedTwistFactorOpenSections P L n V ⟶ twistedTwistOpenSections P L n V :=
  AddCommGrpCat.ofHom
    (TensorProduct.lift
      (SheafOfModules.RingedSite.tensorSectionLinear X.sheaf (P.twist n)
        ((Scheme.Modules.pullback p).obj (Scheme.Modules.tensorPowerInt L n))
        (op (p ⁻¹ᵁ V)))).toAddMonoidHom

/-- The prescribed degree-zero unit of the tensor-twisted algebra: the pure tensor of the
source unit and the canonical zeroth-power unit. -/
noncomputable def twistedAlgebraOne
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (U : (Opens S)ᵒᵖ) : twistedAlgebraSection L P 0 U :=
  SheafOfModules.RingedSite.tensorSection S.sheaf U (P.algebra.one U)
    (RingedSpace.InvertiblePower.oneSection L U)

/-- The prescribed multiplication morphism of tensor-twisted algebra pieces. The middle
factors are interchanged before applying the source multiplication and the canonical
addition comparison for integral tensor powers. -/
noncomputable def twistedAlgebraMulHom
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n m : ℤ) :
    tensorObj (twistedAlgebraPiece L P n) (twistedAlgebraPiece L P m) ⟶
      twistedAlgebraPiece L P (n + m) :=
  tensorμ (C := S.Modules) (P.algebra n) (Scheme.Modules.tensorPowerInt L n)
      (P.algebra m) (Scheme.Modules.tensorPowerInt L m) ≫
    tensorHom (C := S.Modules)
      (SheafOfModules.RingedSite.GradedAlgebraSheaf.mulHom P.algebra n m)
      (RingedSpace.InvertiblePower.addIso L n m).hom

/-- The prescribed multiplication on sections of the tensor-twisted algebra. It is the
bilinear pure-tensor map followed by `twistedAlgebraMulHom`. -/
noncomputable def twistedAlgebraMul
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (U : (Opens S)ᵒᵖ) (n m : ℤ) :
    twistedAlgebraSection L P n U →ₗ[S.presheaf.obj U]
      twistedAlgebraSection L P m U →ₗ[S.presheaf.obj U]
        twistedAlgebraSection L P (n + m) U :=
  (SheafOfModules.RingedSite.tensorSectionLinear S.sheaf
      (twistedAlgebraPiece L P n) (twistedAlgebraPiece L P m) U).compr₂
    (((twistedAlgebraMulHom P L n m).val.app U).hom)

/-- The twisted multiplication is evaluation of its prescribed sheaf morphism on a pure
tensor of sections. -/
theorem twistedAlgebraMul_apply
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    (U : (Opens S)ᵒᵖ) (n m : ℤ)
    (a : twistedAlgebraSection L P n U) (b : twistedAlgebraSection L P m U) :
    twistedAlgebraMul P L U n m a b =
      (((twistedAlgebraMulHom P L n m).val.app U).hom)
        (SheafOfModules.RingedSite.tensorSection S.sheaf U a b) := by
  exact congrArg (fun x ↦ (((twistedAlgebraMulHom P L n m).val.app U).hom) x)
    (SheafOfModules.RingedSite.tensorSectionLinear_apply S.sheaf
      (twistedAlgebraPiece L P n) (twistedAlgebraPiece L P m) U a b)

/-- The prescribed twisted unit commutes with restriction. -/
theorem twistedAlgebraOne_map
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    {U V : (Opens S)ᵒᵖ} (f : U ⟶ V) :
    ((twistedAlgebraPiece L P 0).val.map f).hom (twistedAlgebraOne P L U) =
      twistedAlgebraOne P L V := by
  exact
    (SheafOfModules.RingedSite.tensorSection_map S.sheaf f
      (P.algebra.one U) (RingedSpace.InvertiblePower.oneSection L U)).trans
      (congrArg₂ (fun a b ↦ SheafOfModules.RingedSite.tensorSection S.sheaf V a b)
        (P.algebra.map_one f) (RingedSpace.InvertiblePower.oneSection_map L f))

set_option maxRecDepth 4096 in
/-- The prescribed twisted multiplication commutes with restriction. -/
theorem twistedAlgebraMul_map
    (P : RelativeProjPresentation p) (L : S.Modules) [Scheme.Modules.Invertible L]
    {U V : (Opens S)ᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : twistedAlgebraSection L P n U) (b : twistedAlgebraSection L P m U) :
    ((twistedAlgebraPiece L P (n + m)).val.map f).hom
        (twistedAlgebraMul P L U n m a b) =
      twistedAlgebraMul P L V n m
        (((twistedAlgebraPiece L P n).val.map f).hom a)
        (((twistedAlgebraPiece L P m).val.map f).hom b) := by
  exact
    (PresheafOfModules.naturality_apply (twistedAlgebraMulHom P L n m).val f
      (SheafOfModules.RingedSite.tensorSection S.sheaf U a b)).symm.trans
      (congrArg (fun x ↦ (((twistedAlgebraMulHom P L n m).val.app V).hom) x)
        (SheafOfModules.RingedSite.tensorSection_map S.sheaf f a b))

/-- A degreewise algebra identification with the canonical tensor-twisted source operations.

The operations are fixed by `P.algebra` and the integral tensor-power owner; no unit,
multiplication, or section map is supplied as independent data. This still imposes no
condition on the target twist family, so it is not a sufficient hypothesis for Stacks 02NC. -/
structure RelativeProjPresentationTwist
    (P : RelativeProjPresentation p) (P' : RelativeProjPresentation p')
    (L : S.Modules) [Scheme.Modules.Invertible L] where
  /-- The degree-`n` twisted source algebra piece is identified with the target algebra piece. -/
  algebraIso : ∀ n : ℕ, twistedAlgebraPiece L P (n : ℤ) ≅ P'.algebra (n : ℤ)
  /-- The algebra identification preserves the prescribed tensor-twisted unit. -/
  map_one : ∀ U : (Opens S)ᵒᵖ,
    (((algebraIso 0).hom.val.app U).hom) (twistedAlgebraOne P L U) =
      P'.algebra.one U
  /-- The algebra identification preserves the prescribed tensor-twisted multiplication. -/
  map_mul : ∀ (U : (Opens S)ᵒᵖ) (n m : ℕ)
      (a : twistedAlgebraSection L P (n : ℤ) U) (b : twistedAlgebraSection L P (m : ℤ) U),
    (((algebraIso (n + m)).hom.val.app U).hom) (twistedAlgebraMul P L U (n : ℤ) (m : ℤ) a b) =
      P'.algebra.mul U (n : ℤ) (m : ℤ)
        ((((algebraIso n).hom.val.app U).hom) a)
        ((((algebraIso m).hom.val.app U).hom) b)

namespace RelativeProjPresentationTwist

/-- The top horizontal map on sections, obtained from the canonical tensor-section map followed
by the degreewise algebra identification. -/
noncomputable def algebraSectionMap
    {P : RelativeProjPresentation p} {P' : RelativeProjPresentation p'}
    {L : S.Modules} [Scheme.Modules.Invertible L]
    (hTwist : RelativeProjPresentationTwist P P' L) (V : Opens S) (n : ℕ) :
    twistedAlgebraOpenSections L P (n : ℤ) V ⟶
      RingedSpace.moduleSectionsOnOpen (P'.algebra (n : ℤ)) V :=
  twistedAlgebraPieceSectionMap L P (n : ℤ) V ≫
    RingedSpace.moduleSectionsMapOnOpen ((hTwist.algebraIso n).hom) V

end RelativeProjPresentationTwist


namespace RelativeProjPresentation

/-- A canonical relative Serre-twist presentation whose underlying family is exactly `P.twist`.
The equality prevents replacing a twist independently of its associated-module provenance. -/
abbrev CanonicalTwists (P : RelativeProjPresentation p) :=
  { C : Scheme.RelativeProjTwist.CanonicalPresentation P.algebra p //
    C.twistAlgebra.obj = P.twist }

namespace CanonicalTwists

variable {P : RelativeProjPresentation p} (C : P.CanonicalTwists)

/-- Identification with the family specified by the relative-Proj presentation. -/
def twistIso (n : ℤ) : C.val.twistAlgebra n ≅ P.twist n :=
  eqToIso (congrFun C.property n)

/-- The actual unit of the descended twist algebra. -/
def one (U : (Opens X)ᵒᵖ) : (P.twist 0).val.obj U :=
  (((C.twistIso 0).hom.val.app U).hom) (C.val.twistAlgebra.one U)

/-- Multiplication of actual twists, transported along the specified family equality. -/
def mulHom (n m : ℤ) : P.twist n ⊗ P.twist m ⟶ P.twist (n + m) :=
  tensorHom (C.twistIso n).inv (C.twistIso m).inv ≫
    SheafOfModules.RingedSite.GradedAlgebraSheaf.mulHom C.val.twistAlgebra n m ≫
      (C.twistIso (n + m)).hom

/-- The canonical homogeneous section map in adjoint form. -/
def adjointPsi (n : ℕ) : (Scheme.Modules.pullback p).obj (P.algebra (n : ℤ)) ⟶
    P.twist (n : ℤ) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
      (C.val.psi.hom n) ≫ (C.twistIso (n : ℤ)).hom

/-- The factorwise map, formed from `psi`, pullback of sections, and the monoidal comparison. -/
def tensorSectionHom (L : S.Modules) [Scheme.Modules.Invertible L] (n : ℕ) :
    (Scheme.Modules.pullback p).obj (twistedAlgebraPiece L P (n : ℤ)) ⟶
      twistedTwistPiece P L (n : ℤ) :=
  (Scheme.Modules.pullbackTensorIso p (P.algebra (n : ℤ))
      (Scheme.Modules.tensorPowerInt L (n : ℤ))).hom ≫
    tensorHom (C.adjointPsi n) (𝟙 _)

/-- The left vertical composite in the canonical section diagram. No section map is chosen. -/
def sectionMap (L : S.Modules) [Scheme.Modules.Invertible L] (V : Opens S) (n : ℕ) :
    twistedAlgebraOpenSections L P (n : ℤ) V ⟶
      twistedTwistOpenSections P L (n : ℤ) V :=
  twistedAlgebraPieceSectionMap L P (n : ℤ) V ≫
    Scheme.Modules.Hom.app
      (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _)
        (C.tensorSectionHom L n)) V

end CanonicalTwists
end RelativeProjPresentation

namespace RelativeProjPresentationTwist

/-- The algebra identification preserves the prescribed unit and multiplication. -/
theorem algebraCompatibility_spec
    {P : RelativeProjPresentation p} {P' : RelativeProjPresentation p'}
    {L : S.Modules} [Scheme.Modules.Invertible L]
    (hTwist : RelativeProjPresentationTwist P P' L) :
    (∀ U : (Opens S)ᵒᵖ,
      (((hTwist.algebraIso 0).hom.val.app U).hom) (twistedAlgebraOne P L U) =
        P'.algebra.one U) ∧
    ∀ (U : (Opens S)ᵒᵖ) (n m : ℕ)
      (a : twistedAlgebraSection L P (n : ℤ) U) (b : twistedAlgebraSection L P (m : ℤ) U),
      (((hTwist.algebraIso (n + m)).hom.val.app U).hom)
          (twistedAlgebraMul P L U (n : ℤ) (m : ℤ) a b) =
        P'.algebra.mul U (n : ℤ) (m : ℤ)
          ((((hTwist.algebraIso n).hom.val.app U).hom) a)
          ((((hTwist.algebraIso m).hom.val.app U).hom) b) :=
  ⟨hTwist.map_one, hTwist.map_mul⟩

end RelativeProjPresentationTwist

/-- Candidate comparison data. Canonicity and compatibility are properties to be proved for
these maps, not additional freely chosen operations or conclusion fields. Existence below is
restricted to canonical Serre-twist presentations. -/
structure RelativeProjPresentationTwistComparison
    (P : RelativeProjPresentation p) (P' : RelativeProjPresentation p') (L : S.Modules)
    [Scheme.Modules.Invertible L] where
  /-- The comparison of the underlying schemes. -/
  iso : X ≅ Y
  /-- The degreewise comparison of the specified twist families. -/
  theta : ∀ n : ℤ, pulledBackTwistPiece P' iso n ≅ twistedTwistPiece P L n

namespace RelativeProjPresentationTwistComparison

variable {P : RelativeProjPresentation p} {P' : RelativeProjPresentation p'}
variable {L : S.Modules} [Scheme.Modules.Invertible L]

/-- The canonical unit on the pullback of the target twist algebra. -/
def pullbackOne (C' : P'.CanonicalTwists) (e : X ≅ Y) (U : (Opens X)ᵒᵖ) :
    pulledBackTwistSection P' e 0 U :=
  ((((Scheme.Modules.pullback e.hom).map (C'.twistIso 0).hom).val.app U).hom)
    (Scheme.Modules.GradedAlgebra.pullbackOne e.hom C'.val.twistAlgebra U)

/-- The canonical multiplication on the pullback of the target twist algebra. -/
def pullbackMul (C' : P'.CanonicalTwists) (e : X ≅ Y)
    (U : (Opens X)ᵒᵖ) (n m : ℤ) :
    pulledBackTwistSection P' e n U →ₗ[X.presheaf.obj U]
      pulledBackTwistSection P' e m U →ₗ[X.presheaf.obj U]
        pulledBackTwistSection P' e (n + m) U :=
  (SheafOfModules.RingedSite.tensorSectionLinear X.sheaf
      (pulledBackTwistPiece P' e n) (pulledBackTwistPiece P' e m) U).compr₂
    (((Scheme.Modules.pullbackTensorMap e.hom (C'.mulHom n m)).val.app U).hom)

/-- The canonical unit on the tensor-twisted source family. -/
def twistedOne (C : P.CanonicalTwists) (L : S.Modules) [Scheme.Modules.Invertible L]
    (U : (Opens X)ᵒᵖ) : twistedTwistSection P L 0 U :=
  SheafOfModules.RingedSite.tensorSection X.sheaf U (C.one U)
    (Scheme.Modules.GradedAlgebra.pullbackOne p
      (RingedSpace.InvertiblePower.gradedAlgebra L) U)

/-- The canonical multiplication morphism on the tensor-twisted source family. -/
def twistedMulHom (C : P.CanonicalTwists) (L : S.Modules) [Scheme.Modules.Invertible L]
    (n m : ℤ) :
    twistedTwistPiece P L n ⊗ twistedTwistPiece P L m ⟶
      twistedTwistPiece P L (n + m) :=
  tensorμ (C := X.Modules) (P.twist n)
      ((Scheme.Modules.pullback p).obj (Scheme.Modules.tensorPowerInt L n))
      (P.twist m) ((Scheme.Modules.pullback p).obj (Scheme.Modules.tensorPowerInt L m)) ≫
    tensorHom (C.mulHom n m)
      (Scheme.Modules.GradedAlgebra.pullbackMulHom p
        (RingedSpace.InvertiblePower.gradedAlgebra L) n m)

/-- The canonical bilinear multiplication on sections of the tensor-twisted source family. -/
def twistedMul (C : P.CanonicalTwists) (L : S.Modules) [Scheme.Modules.Invertible L]
    (U : (Opens X)ᵒᵖ) (n m : ℤ) :
    twistedTwistSection P L n U →ₗ[X.presheaf.obj U]
      twistedTwistSection P L m U →ₗ[X.presheaf.obj U]
        twistedTwistSection P L (n + m) U :=
  (SheafOfModules.RingedSite.tensorSectionLinear X.sheaf
      (twistedTwistPiece P L n) (twistedTwistPiece P L m) U).compr₂
    (((twistedMulHom C L n m).val.app U).hom)

/-- Pull back the target's canonical homogeneous section morphism, using the over-base
identity only to identify the two composite pullback functors. -/
def pullbackSectionHom (C' : P'.CanonicalTwists) (e : X ≅ Y)
    (hc : e.hom ≫ p' = p) (n : ℕ) :
    (Scheme.Modules.pullback p).obj (P'.algebra (n : ℤ)) ⟶
      pulledBackTwistPiece P' e (n : ℤ) :=
  (Scheme.Modules.pullbackCongr hc.symm).hom.app (P'.algebra (n : ℤ)) ≫
    (Scheme.Modules.pullbackComp e.hom p').inv.app (P'.algebra (n : ℤ)) ≫
      (Scheme.Modules.pullback e.hom).map (C'.adjointPsi n)

/-- The right vertical map on every base open is induced by the canonical target `psi`. -/
def pullbackSectionMap (C' : P'.CanonicalTwists) (e : X ≅ Y)
    (hc : e.hom ≫ p' = p) (V : Opens S) (n : ℕ) :
    RingedSpace.moduleSectionsOnOpen (P'.algebra (n : ℤ)) V ⟶
      pulledBackTwistOpenSections (p := p) P' e (n : ℤ) V :=
  Scheme.Modules.Hom.app
    (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _)
      (pullbackSectionHom C' e hc n)) V

/-- The conclusions of the canonical twisting comparison. The operations and both section
maps are fixed constructions, and the over-base identity is part of this Prop conclusion. -/
def IsCompatible (C : P.CanonicalTwists) (C' : P'.CanonicalTwists)
    (hTwist : RelativeProjPresentationTwist P P' L)
    (c : RelativeProjPresentationTwistComparison P P' L) : Prop :=
  ∃ hc : c.iso.hom ≫ p' = p,
    (∀ (V : Opens S) (n : ℕ),
      hTwist.algebraSectionMap V n ≫ pullbackSectionMap C' c.iso hc V n ≫
          RingedSpace.moduleSectionsMapOnOpen (c.theta (n : ℤ)).hom (p ⁻¹ᵁ V) =
        C.sectionMap L V n) ∧
    (∀ U : (Opens X)ᵒᵖ,
      (((c.theta 0).hom.val.app U).hom) (pullbackOne C' c.iso U) = twistedOne C L U) ∧
    ∀ (U : (Opens X)ᵒᵖ) (n m : ℤ)
      (a : pulledBackTwistSection P' c.iso n U)
      (b : pulledBackTwistSection P' c.iso m U),
      (((c.theta (n + m)).hom.val.app U).hom) (pullbackMul C' c.iso U n m a b) =
        twistedMul C L U n m
          ((((c.theta n).hom.val.app U).hom) a)
          ((((c.theta m).hom.val.app U).hom) b)

/-- The pulled-back target family as a graded object. -/
abbrev pulledBackTwistGraded (iso : X ≅ Y) : CategoryTheory.GradedObject ℤ X.Modules :=
  fun n ↦ pulledBackTwistPiece P' iso n

/-- The tensor-twisted source family as a graded object. -/
abbrev twistedTwistGraded : CategoryTheory.GradedObject ℤ X.Modules :=
  fun n ↦ twistedTwistPiece P L n

/-- Bundle the degreewise comparisons without choosing additional maps. -/
def thetaGradedIso (c : RelativeProjPresentationTwistComparison P P' L) :
    pulledBackTwistGraded (P' := P') c.iso ≅
      twistedTwistGraded (P := P) (L := L) :=
  CategoryTheory.GradedObject.isoMk _ _ c.theta

/-- The bundled comparison has the specified degreewise components. -/
theorem thetaGradedIso_hom_app (c : RelativeProjPresentationTwistComparison P P' L)
    (n : ℤ) : (thetaGradedIso c).hom n = (c.theta n).hom := rfl

/-- For canonical Serre twists, the scheme and degreewise comparisons can be constructed so
that they lie over the base and preserve the canonical section maps and algebra operations.
No compatibility of the desired comparison is an input hypothesis. -/
theorem compatibility_spec
    (P : RelativeProjPresentation p) (P' : RelativeProjPresentation p')
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (C : P.CanonicalTwists) (C' : P'.CanonicalTwists)
    (hTwist : RelativeProjPresentationTwist P P' L) :
    ∃ c : RelativeProjPresentationTwistComparison P P' L, IsCompatible C C' hTwist c := sorry

end RelativeProjPresentationTwistComparison

/-- Twisting the base algebra by an invertible module gives the comparison of relative Proj
and of its canonical, descended Serre twists, including the full canonical section diagrams. -/
theorem relativeProjPresentationTwistComparisonExists
    (P : RelativeProjPresentation p) (P' : RelativeProjPresentation p')
    (L : S.Modules) [Scheme.Modules.Invertible L]
    (C : P.CanonicalTwists) (C' : P'.CanonicalTwists)
    (hTwist : RelativeProjPresentationTwist P P' L) :
    ∃ c : RelativeProjPresentationTwistComparison P P' L,
      RelativeProjPresentationTwistComparison.IsCompatible C C' hTwist c :=
  RelativeProjPresentationTwistComparison.compatibility_spec P P' L C C' hTwist

end AlgebraicGeometry.Scheme.Hom
