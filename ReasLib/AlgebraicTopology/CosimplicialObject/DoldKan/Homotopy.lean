module

public import ReasLib.Algebra.Homology.Homotopy.Whisker
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Comparison
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Cosimplicial homotopies on normalized cochains

Normalized cochains carry product-free cosimplicial homotopies to chain homotopies.  This is the
abelian, quotient-defined companion to the preadditive alternating-coface result.

@stack 01A0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a b : U ⟶ V}

namespace homotopyRel.normalizedCochain

/-- The normalized cochain complex functor maps product-free cosimplicial homotopy into cochain
homotopy. -/
@[stacks 01A0 "normalized-cochain functor maps homotopy relations"]
instance isMappedBy :
    HomRel.IsMappedBy (homotopyRel A) normalizedCochainComplex.functor
      (homotopic A (ComplexShape.up ℕ)) where
  map_rel := by
    intro U V a b h
    change Relation.EqvGen DeltaOneHomotopy.directed a b at h
    induction h with
    | rel x y hxy =>
        obtain ⟨H⟩ := hxy
        exact ⟨_root_.Homotopy.ofSplitMono
          (normalizedCochainComplex.ι.splitMono (A := A)) H.alternatingCoface⟩
    | refl x => exact ⟨_root_.Homotopy.refl _⟩
    | symm x y hxy ih =>
        obtain ⟨H⟩ := ih
        exact ⟨H.symm⟩
    | trans x y z hxy hyz ihxy ihyz =>
        obtain ⟨H⟩ := ihxy
        obtain ⟨K⟩ := ihyz
        exact ⟨H.trans K⟩

end homotopyRel.normalizedCochain

namespace normalizedCochainComplex

/-- The normalized-cochain map induced by a cosimplicial morphism factors through the
alternating-coface map using the canonical section and quotient. -/
@[reassoc, stacks 01A0 "normalized-cochain factorization through alternating cofaces"]
theorem map_eq_factorization (f : U ⟶ V) :
    normalizedCochainComplex.functor.map f =
      ι U ≫ (alternatingCofaceMapComplex A).map f ≫ π V := by
  simpa only [Category.assoc, normalizedCochainComplex.ι.natTrans.app,
    normalizedCochainComplex.π.natTrans.app, normalizedCochainComplex.ι.splitMono] using
    (CategoryTheory.SplitMono.map_eq_factorization
      (normalizedCochainComplex.ι.splitMono (A := A)) f)

end normalizedCochainComplex

namespace DeltaOneHomotopy

/-- A product-free `Δ[1]`-homotopy induces a concrete homotopy between the corresponding maps
of normalized cochain complexes. -/
@[stacks 01A0 "directed homotopy on normalized cochains"]
noncomputable def normalizedCochain (H : DeltaOneHomotopy a b) :
    _root_.Homotopy
      (normalizedCochainComplex.functor.map a)
      (normalizedCochainComplex.functor.map b) :=
  _root_.Homotopy.ofSplitMono
    (normalizedCochainComplex.ι.splitMono (A := A)) H.alternatingCoface

namespace normalizedCochain

/-- The degree-`(n + 1, n)` component of the induced normalized-cochain homotopy is obtained by
restricting the corresponding alternating-coface component along the canonical retract. -/
@[stacks 01A0 "normalized-cochain homotopy component"]
theorem hom (H : DeltaOneHomotopy a b) (n : ℕ) :
    H.normalizedCochain.hom (n + 1) n =
      (normalizedCochainComplex.ι U).f (n + 1) ≫
        H.alternatingCoface.hom (n + 1) n ≫
          (normalizedCochainComplex.π V).f n := by
  exact Homotopy.ofSplitMono_hom
    (normalizedCochainComplex.ι.splitMono (A := A)) H.alternatingCoface
    (n + 1) n

end normalizedCochain

end DeltaOneHomotopy

/-- Product-free `Δ[1]`-homotopic cosimplicial morphisms induce the canonical chain-homotopy
relation on normalized cochain complexes. -/
@[stacks 01A0 "homotopic maps on normalized cochains"]
theorem DeltaOneHomotopic.normalizedCochain (h : DeltaOneHomotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      (normalizedCochainComplex.functor.map a)
      (normalizedCochainComplex.functor.map b) := by
  exact HomRel.IsMappedBy.map_rel (r := homotopyRel A)
    (F := normalizedCochainComplex.functor) (s := homotopic A (ComplexShape.up ℕ)) h

/-- Under an available `Δ[1]` cotensor, normalized cochains preserve the source-facing
cotensor-valued cosimplicial homotopy relation. -/
@[stacks 01A0 "cotensor homotopy on normalized cochains"]
theorem Homotopic.normalizedCochain
    {b : U ⟶ V} [HasCotensor (Δ[1] : SSet.{0}) V]
    (h : Homotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      (normalizedCochainComplex.functor.map a)
      (normalizedCochainComplex.functor.map b) := by
  exact DeltaOneHomotopic.normalizedCochain (Homotopic.toDeltaOne h)

section Canonical

namespace homotopyRel.degenerate.normalized

/-- The source normalized functor maps product-free cosimplicial homotopy into cochain
homotopy. -/
@[stacks 01A0 "source normalized functor maps homotopy relations"]
instance isMappedBy :
    HomRel.IsMappedBy (homotopyRel A)
      (DoldKan.degenerate.normalized.functor (A := A))
      (homotopic A (ComplexShape.up ℕ)) where
  map_rel := by
    intro U V a b h
    change Relation.EqvGen DeltaOneHomotopy.directed a b at h
    induction h with
    | rel x y hxy =>
        obtain ⟨H⟩ := hxy
        exact ⟨_root_.Homotopy.ofSplitMono
          (DoldKan.degenerate.normalized.ι.splitMono (A := A)) H.alternatingCoface⟩
    | refl x => exact ⟨_root_.Homotopy.refl _⟩
    | symm x y hxy ih =>
        obtain ⟨H⟩ := ih
        exact ⟨H.symm⟩
    | trans x y z hxy hyz ihxy ihyz =>
        obtain ⟨H⟩ := ihxy
        obtain ⟨K⟩ := ihyz
        exact ⟨H.trans K⟩

end homotopyRel.degenerate.normalized

namespace DeltaOneHomotopy.degenerate

/-- A directed product-free cosimplicial homotopy induces a homotopy on the source normalized
quotient. -/
@[stacks 01A0 "directed homotopy on source normalizeds"]
noncomputable def normalized (H : DeltaOneHomotopy a b) :
    _root_.Homotopy
      ((DoldKan.degenerate.normalized.functor (A := A)).map a)
      ((DoldKan.degenerate.normalized.functor (A := A)).map b) :=
  _root_.Homotopy.ofSplitMono
    (DoldKan.degenerate.normalized.ι.splitMono (A := A)) H.alternatingCoface

end DeltaOneHomotopy.degenerate

namespace DeltaOneHomotopy.degenerate.normalized

/-- The degree-`(n + 1, n)` component of the source normalized homotopy. -/
@[stacks 01A0 "source normalized homotopy component"]
theorem hom (H : DeltaOneHomotopy a b) (n : ℕ) :
    (DeltaOneHomotopy.degenerate.normalized H).hom (n + 1) n =
      (DoldKan.degenerate.normalized.ι (A := A) U).f (n + 1) ≫
        H.alternatingCoface.hom (n + 1) n ≫
          (DoldKan.degenerate.normalized.π (A := A) V).f n := by
  exact Homotopy.ofSplitMono_hom
    (DoldKan.degenerate.normalized.ι.splitMono (A := A)) H.alternatingCoface
    (n + 1) n

end DeltaOneHomotopy.degenerate.normalized

namespace DeltaOneHomotopic.degenerate

/-- The source normalized functor sends product-free homotopic maps to cochain-homotopic
maps. -/
@[stacks 01A0 "homotopic maps on source normalizeds"]
theorem normalized (h : DeltaOneHomotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      ((DoldKan.degenerate.normalized.functor (A := A)).map a)
      ((DoldKan.degenerate.normalized.functor (A := A)).map b) := by
  exact HomRel.IsMappedBy.map_rel (r := homotopyRel A)
    (F := DoldKan.degenerate.normalized.functor (A := A))
    (s := homotopic A (ComplexShape.up ℕ)) h

end DeltaOneHomotopic.degenerate

namespace Homotopic.degenerate

/-- The source normalized functor also preserves cotensor-valued cosimplicial homotopy
whenever the target cotensor exists. -/
@[stacks 01A0 "cotensor homotopy on source normalizeds"]
theorem normalized
    {b : U ⟶ V} [HasCotensor (Δ[1] : SSet.{0}) V]
    (h : Homotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      ((DoldKan.degenerate.normalized.functor (A := A)).map a)
      ((DoldKan.degenerate.normalized.functor (A := A)).map b) := by
  exact DeltaOneHomotopic.degenerate.normalized (Homotopic.toDeltaOne h)

end Homotopic.degenerate

end Canonical


namespace DoldKan.degenerate.normalized.transported

/-- The historical image-quotient homotopy algorithm, retained with its original retract. -/
def mapHomotopy (H : DeltaOneHomotopy a b) :
    _root_.Homotopy ((functor (A := A)).map a) ((functor (A := A)).map b) :=
  _root_.Homotopy.ofSplitMono (ι.splitMono (A := A)) H.alternatingCoface

/-- Its components use exactly the historical section and projection. -/
theorem mapHomotopy_hom (H : DeltaOneHomotopy a b) (n : ℕ) :
    (mapHomotopy H).hom (n + 1) n = (ι U).f (n + 1) ≫
      H.alternatingCoface.hom (n + 1) n ≫ (π V).f n :=
  Homotopy.ofSplitMono_hom (ι.splitMono (A := A)) H.alternatingCoface (n + 1) n

end DoldKan.degenerate.normalized.transported

end CategoryTheory.CosimplicialObject
