module

public import Mathlib.Combinatorics.Quiver.Path
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry
namespace SchemeOverField
namespace RationalTail

/-- A single rational-tail contraction, including its selected tail, contraction morphism,
and identification of the target with the complementary closure. -/
structure Contraction {k : Type u} [Field k] (X Y : SchemeOverField k) where
  /-- The rational tail selected for contraction. -/
  tail : RationalTail X
  /-- The contraction morphism over the ground field. -/
  hom : X ⟶ Y
  /-- The target is identified with the scheme-theoretic closure of the complement. -/
  targetIso : complementOver X tail.component ≅ Y
  /-- On the complementary closure, the contraction agrees with the target identification. -/
  restrictsToComplement :
    (complementIdeal X tail.component).subschemeι ≫ hom.left = targetIso.hom.left
  /-- On the selected component, the contraction is the canonical collapse. -/
  restrictsToComponent :
    (componentIdeal X tail.component).subschemeι ≫ hom.left =
      tail.collapse ≫ targetIso.hom.left

namespace Contraction

/-- Construct a rational-tail contraction from its explicit geometric data and restriction
laws. -/
def ofData {k : Type u} [Field k] (X Y : SchemeOverField k)
    (tail : RationalTail X) (hom : X ⟶ Y)
    (targetIso : complementOver X tail.component ≅ Y)
    (restrictsToComplement :
      (complementIdeal X tail.component).subschemeι ≫ hom.left = targetIso.hom.left)
    (restrictsToComponent :
      (componentIdeal X tail.component).subschemeι ≫ hom.left =
        tail.collapse ≫ targetIso.hom.left) :
    Contraction X Y :=
  { tail := tail
    hom := hom
    targetIso := targetIso
    restrictsToComplement := restrictsToComplement
    restrictsToComponent := restrictsToComponent }

/-- A rational-tail contraction satisfies its complementary and component restriction laws. -/
theorem spec {k : Type u} [Field k] {X Y : SchemeOverField k}
    (step : Contraction X Y) :
    (complementIdeal X step.tail.component).subschemeι ≫ step.hom.left =
        step.targetIso.hom.left ∧
      (componentIdeal X step.tail.component).subschemeι ≫ step.hom.left =
        step.tail.collapse ≫ step.targetIso.hom.left :=
  ⟨step.restrictsToComplement, step.restrictsToComponent⟩

/-- The complementary section makes pullback of global functions injective. -/
theorem targetGlobalSections {k : Type u} [Field k] {X Y : SchemeOverField k}
    (step : Contraction X Y)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)) :
    Function.Bijective (Scheme.Hom.globalSectionsMap Y.hom) := by
  let j := step.targetIso.inv.left ≫ (complementIdeal X step.tail.component).subschemeι
  have hj : j ≫ step.hom.left = 𝟙 Y.left := by
    dsimp [j]
    erw [Category.assoc, step.restrictsToComplement]
    change (step.targetIso.inv ≫ step.targetIso.hom).left = _
    simp
  have hinj : Function.Injective step.hom.left.appTop := by
    have hleft : Function.LeftInverse j.appTop step.hom.left.appTop := by
      intro a
      change (step.hom.left.appTop ≫ j.appTop) a = a
      rw [← Scheme.Hom.comp_appTop, hj]
      rfl
    exact hleft.injective
  have hcomp (a : k) : step.hom.left.appTop
      (Scheme.Hom.globalSectionsMap Y.hom a) =
      Scheme.Hom.globalSectionsMap X.hom a := by
    have hmap : CommRingCat.ofHom (Scheme.Hom.globalSectionsMap X.hom) =
        CommRingCat.ofHom (Scheme.Hom.globalSectionsMap Y.hom) ≫
          step.hom.left.appTop := by
      change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop =
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appTop) ≫
          step.hom.left.appTop
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, step.hom.w]
    exact (congrArg (fun f : CommRingCat.of k ⟶ Γ(X.left, ⊤) => f a) hmap).symm
  constructor
  · intro a b hab
    apply h_global.1
    rw [← hcomp a, ← hcomp b, hab]
  · intro b
    obtain ⟨a, ha⟩ := h_global.2 (step.hom.left.appTop b)
    exact ⟨a, hinj (by rw [hcomp, ha])⟩

/-- A single contraction preserves dimension using only properness and constant global
functions. Nodal singularities are not needed for this topological argument. -/
theorem targetDimension {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (step : Contraction X Y)
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)) :
    topologicalKrullDim Y.left = 1 := by
  have hsupport : ((complementIdeal X step.tail.component).support : Set X.left) =
      closure (step.tail.component : Set X.left)ᶜ := by
    change (((componentIdeal X step.tail.component).openComplement.ι).ker.support : Set X.left) = _
    rw [Scheme.Hom.support_ker, Scheme.Opens.range_ι]
    change closure ((componentIdeal X step.tail.component).support : Set X.left)ᶜ = _
    unfold componentIdeal
    rw [Scheme.IdealSheafData.support_vanishingIdeal]
    rfl
  have hnonempty : ((step.tail.component : Set X.left)ᶜ).Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    obtain ⟨p⟩ := step.tail.complement_nonempty
    have hp : p.1 ∈ ((complementIdeal X step.tail.component).support : Set X.left) := p.2
    simpa [hsupport, hempty] using hp
  obtain ⟨x, hx⟩ := hnonempty
  let W : irreducibleComponents X.left :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hW : (W : Set X.left) ⊆ (complementIdeal X step.tail.component).support := by
    rw [hsupport]
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen W.2.1.2
      (isClosed_of_mem_irreducibleComponents _ step.tail.component.2).isOpen_compl
      ⟨x, mem_irreducibleComponent, hx⟩).trans
        (closure_mono Set.inter_subset_right)
  have hWdim : topologicalKrullDim (W : Set X.left) = 1 := by
    have h := componentOver_dimension_eq_one X h_dimension h_global W
    change topologicalKrullDim ((componentIdeal X W).support : Set X.left) = 1 at h
    unfold componentIdeal at h
    rw [Scheme.IdealSheafData.support_vanishingIdeal] at h
    exact h
  have hdim : topologicalKrullDim (complementOver X step.tail.component).left = 1 := by
    apply le_antisymm
    · exact ((complementIdeal X step.tail.component).subschemeι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le).trans_eq h_dimension
    · rw [← hWdim]
      exact (Topology.IsEmbedding.inclusion hW).isInducing.topologicalKrullDim_le
  apply le_antisymm
  · exact (step.targetIso.inv.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le).trans_eq hdim
  · rw [← hdim]
    exact step.targetIso.hom.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

end Contraction

end RationalTail
end SchemeOverField
end AlgebraicGeometry

/-- A finite sequence of rational-tail contractions from a scheme to an explicitly chosen
endpoint, represented as a path in the reversed quiver of contraction steps. -/
def AlgebraicGeometry.SchemeOverField.RationalTail.ContractionChain {k : Type u} [Field k]
    (X Y : SchemeOverField k) :=
  @Quiver.Path (SchemeOverField k) ⟨fun target source => Contraction source target⟩ Y X

namespace AlgebraicGeometry
namespace SchemeOverField
namespace RationalTail

namespace ContractionChain

/-- The empty contraction sequence from a scheme to itself. -/
def refl {k : Type u} [Field k] (X : SchemeOverField k) : ContractionChain X X :=
  @Quiver.Path.nil (SchemeOverField k) ⟨fun target source => Contraction source target⟩ X

/-- Prepend one rational-tail contraction to a finite contraction sequence. -/
def cons {k : Type u} [Field k] {X Y Z : SchemeOverField k}
    (step : Contraction X Y) (tail : ContractionChain Y Z) : ContractionChain X Z :=
  @Quiver.Path.cons (SchemeOverField k) ⟨fun target source => Contraction source target⟩
    Z Y X tail step

/-- The morphism represented by a contraction chain is the composite of its step maps. -/
def map {k : Type u} [Field k] {X Y : SchemeOverField k}
    (chain : ContractionChain X Y) : X ⟶ Y :=
  @Quiver.Path.rec (SchemeOverField k) ⟨fun target source => Contraction source target⟩
    Y (fun source _ => source ⟶ Y) (𝟙 Y)
    (fun {_ _} _ step tailMap => step.hom ≫ tailMap) X chain

/-- Regard one rational-tail contraction as a one-step contraction chain. -/
def single {k : Type u} [Field k] {X Y : SchemeOverField k}
    (step : Contraction X Y) : ContractionChain X Y :=
  cons step (refl Y)

/-- The map of the empty contraction chain is the identity. -/
theorem map_refl {k : Type u} [Field k] (X : SchemeOverField k) :
    (refl X : ContractionChain X X).map = 𝟙 X := rfl

/-- The map of a cons chain is the first contraction followed by the remaining composite. -/
theorem map_cons {k : Type u} [Field k] {X Y Z : SchemeOverField k}
    (step : Contraction X Y) (rest : ContractionChain Y Z) :
    (cons step rest).map = step.hom ≫ rest.map := rfl

/-- A rational-tail contraction chain preserves properness over the ground field. -/
theorem targetProper {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (chain : ContractionChain X Y) : IsProper Y.hom := by
  let P : ∀ {X Y : SchemeOverField k}, ContractionChain X Y →
      IsProper X.hom → IsProper Y.hom := fun {X Y} chain hX =>
    @Quiver.Path.rec (SchemeOverField k)
      ⟨fun target source => Contraction source target⟩ Y
      (fun source _ => IsProper source.hom → IsProper Y.hom)
      (fun h => h)
      (fun {b c} _ (step : Contraction c b) ih hsource => by
        letI : IsProper c.hom := hsource
        letI : IsProper (complementOver c step.tail.component).hom := by
          change IsProper ((complementIdeal c _).subschemeι ≫ c.hom)
          infer_instance
        have hcomp : IsProper (step.targetIso.hom.left ≫ b.hom) := by
          rw [step.targetIso.hom.w]
          infer_instance
        have htarget : IsProper b.hom :=
          (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)
            step.targetIso.hom.left b.hom).mp hcomp
        letI : IsProper b.hom := htarget
        exact ih htarget)
      X chain hX
  exact P chain ‹IsProper X.hom›

/-- A rational-tail contraction chain preserves one-dimensionality. -/
theorem targetDimension {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (chain : ContractionChain X Y)
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) :
    topologicalKrullDim Y.left = 1 := by
  exact (@Quiver.Path.rec (SchemeOverField k)
    ⟨fun target source => Contraction source target⟩ Y
    (fun source _ => IsProper source.hom → topologicalKrullDim source.left = 1 →
      Function.Bijective (Scheme.Hom.globalSectionsMap source.hom) →
        topologicalKrullDim Y.left = 1)
    (fun _ hdim _ => hdim)
    (fun {b c} _ (step : Contraction c b) ih hproper hdim hglobal => by
      letI : IsProper c.hom := hproper
      exact ih (single step).targetProper (step.targetDimension hdim hglobal)
        (step.targetGlobalSections hglobal)) X chain)
    ‹IsProper X.hom› h_dimension h_global

/-- A rational-tail contraction chain preserves constant global functions. -/
theorem targetGlobalSections {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (chain : ContractionChain X Y)
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) :
    Function.Bijective (Scheme.Hom.globalSectionsMap Y.hom) := by
  exact (@Quiver.Path.rec (SchemeOverField k)
    ⟨fun target source => Contraction source target⟩ Y
    (fun source _ => Function.Bijective (Scheme.Hom.globalSectionsMap source.hom) →
      Function.Bijective (Scheme.Hom.globalSectionsMap Y.hom))
    (fun h => h)
    (fun {_ _} _ step ih h => ih (step.targetGlobalSections h)) X chain) h_global

/-- A rational-tail contraction chain preserves at-worst-nodal singularities. -/
theorem targetAtWorstNodal {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (chain : ContractionChain X Y)
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) :
    atWorstNodal Y := sorry

/-- A rational-tail contraction chain preserves the genus. -/
theorem targetGenusEq {k : Type u} [Field k] {X Y : SchemeOverField k}
    [IsProper X.hom] (chain : ContractionChain X Y)
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) :
    Scheme.Hom.cohomologyFinrank Y.hom
        (SheafOfModules.unit Y.left.ringCatSheaf : Y.left.Modules) 1 =
      Scheme.Hom.cohomologyFinrank X.hom
        (SheafOfModules.unit X.left.ringCatSheaf : X.left.Modules) 1 := sorry

end ContractionChain

end RationalTail
end SchemeOverField
end AlgebraicGeometry
