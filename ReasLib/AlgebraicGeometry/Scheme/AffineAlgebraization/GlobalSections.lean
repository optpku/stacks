module

public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.CategoryTheory.Functor.SectionsTerminal
public import ReasLib.Topology.Sheaves.Glue
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison

/-!
# Global-section comparison for affine algebraization

This file compares the neighborhood-colimit presentation of ideal-power quotient sections with
their global sections and constructs the resulting map to the infinitesimal inverse limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The two-open cover used to extend a quotient section: its given neighborhood and the
complement of the ideal support. -/
def supportExtensionCover (S : AffineAlgebraizationSetup A) (V : OpenNeighborhoods S) :
    Bool → Opens S.U
  | false => V.1
  | true => (idealOnOpen S).openComplement

/-- The neighborhood and the complement of the ideal support cover the whole open `S.U`. -/
theorem supportExtensionCover_covers (S : AffineAlgebraizationSetup A)
    (V : OpenNeighborhoods S) :
    (⊤ : Opens S.U) ≤ ⨆ b, supportExtensionCover S V b := by
  intro x _
  by_cases hx : x ∈ (idealOnOpen S).support
  · exact (le_iSup (supportExtensionCover S V) false) (V.property hx)
  · exact (le_iSup (supportExtensionCover S V) true) hx

/-- Every ideal-power quotient is supported on the support of the restricted ideal. -/
theorem powerQuotientStage_support_subset (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) :
    SheafOfModules.support
        (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
          (idealOnOpen S).toSubobject M n) ⊆
      (idealOnOpen S).support := sorry

/-- Local data for extending a quotient section: the given section on its neighborhood and zero
off the ideal support. -/
def supportExtensionFamily (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S)
    (s : (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1)) :
    ∀ b : Bool,
      (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n).val.obj (op (supportExtensionCover S V b))
  | false => s
  | true => 0

set_option backward.isDefEq.respectTransparency false in
/-- The local data for a supported quotient section agree on the overlap. -/
theorem supportExtensionFamily_compatible (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S)
    (s : (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1)) :
    TopCat.Presheaf.IsCompatible
      ((SheafOfModules.toSheaf S.U.toScheme.ringCatSheaf).obj
        (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
          (idealOnOpen S).toSubobject M n)).obj
      (supportExtensionCover S V) (supportExtensionFamily S M n V s) := by
  let Q := SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
    (idealOnOpen S).toSubobject M n
  intro b c
  cases b <;> cases c
  all_goals try rfl
  all_goals
    apply TopCat.Presheaf.section_ext
      ((SheafOfModules.toSheaf S.U.toScheme.ringCatSheaf).obj Q)
    intro x hx
    have hxout : x ∉ (idealOnOpen S).support := by
      first | exact hx.2 | exact hx.1
    have hz : IsZero (TopCat.Presheaf.stalk
        (C := AddCommGrpCat.{u}) Q.val.presheaf x) := by
      by_contra hn
      exact hxout (powerQuotientStage_support_subset S M n hn)
    exact @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hz) _ _

/-- A quotient section on a neighborhood, extended by zero to the whole open `S.U`. -/
noncomputable def supportExtensionTopSection (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S)
    (s : (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1)) :
    (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op (⊤ : Opens S.U)) :=
  TopCat.Sheaf.glueOfCompatibleFamily
    ((SheafOfModules.toSheaf S.U.toScheme.ringCatSheaf).obj
      (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n))
    (supportExtensionCover S V) ⊤ (fun _ ↦ homOfLE le_top)
    (supportExtensionCover_covers S V) (supportExtensionFamily S M n V s)
    (supportExtensionFamily_compatible S M n V s)

/-- The top section obtained by gluing has the prescribed value on each cover member. -/
theorem supportExtensionTopSection_restrict (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S)
    (s : (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1)) (b : Bool) :
    (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.presheaf.map
        (homOfLE (le_top : supportExtensionCover S V b ≤ ⊤)).op
        (supportExtensionTopSection S M n V s) = supportExtensionFamily S M n V s b := by
  exact TopCat.Sheaf.glueOfCompatibleFamily_spec
    ((SheafOfModules.toSheaf S.U.toScheme.ringCatSheaf).obj
      (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n))
    (supportExtensionCover S V) ⊤ (fun _ ↦ homOfLE le_top)
    (supportExtensionCover_covers S V) (supportExtensionFamily S M n V s)
    (supportExtensionFamily_compatible S M n V s) b

/-- Extension by zero sends a quotient section on a neighborhood to a global section. -/
noncomputable def supportedSectionExtension (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S) :
    ((SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1) : Type u) ⟶
      (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n).sections :=
  ↾fun s ↦
    (Functor.sectionsEquivTerminal
      ((SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n).val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop).symm
      (supportExtensionTopSection S M n V s)

/-- Restricting a supported extension to its original neighborhood recovers the section. -/
theorem supportedSectionExtension_eval (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) (V : OpenNeighborhoods S)
    (s : (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).val.obj (op V.1)) :
    (supportedSectionExtension S M n V s).val (op V.1) = s := by
  let Q := SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
    (idealOnOpen S).toSubobject M n
  change ((Functor.sectionsEquivTerminal
    (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop).symm
    (supportExtensionTopSection S M n V s)).val (op V.1) = s
  rw [Functor.sectionsEquivTerminal_symm_apply]
  exact supportExtensionTopSection_restrict S M n V s false

set_option backward.isDefEq.respectTransparency false in
/-- Supported extension is compatible with restriction between neighborhoods. -/
theorem supportedSectionExtension_naturality (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) {V W : (OpenNeighborhoods S)ᵒᵖ}
    (f : V ⟶ W) :
    (neighborhoodQuotientSectionsDiagram S M n).map f ≫
        supportedSectionExtension S M n W.unop =
      supportedSectionExtension S M n V.unop := by
  let Q := SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
    (idealOnOpen S).toSubobject M n
  apply ConcreteCategory.hom_ext
  intro s
  apply (Functor.sectionsEquivTerminal
    (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop).injective
  change (Functor.sectionsEquivTerminal
    (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop)
      ((Functor.sectionsEquivTerminal
        (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop).symm
        (supportExtensionTopSection S M n W.unop
          ((neighborhoodQuotientSectionsDiagram S M n).map f s))) =
    (Functor.sectionsEquivTerminal
      (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop)
      ((Functor.sectionsEquivTerminal
        (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ⊤ isTerminalTop).symm
        (supportExtensionTopSection S M n V.unop s))
  simp only [Equiv.apply_symm_apply]
  apply TopCat.Sheaf.eq_of_locally_eq'
    ((SheafOfModules.toSheaf S.U.toScheme.ringCatSheaf).obj Q)
    (supportExtensionCover S W.unop) ⊤ (fun _ ↦ homOfLE le_top)
    (supportExtensionCover_covers S W.unop)
  intro b
  change Q.val.presheaf.map
      (homOfLE (le_top : supportExtensionCover S W.unop b ≤ ⊤)).op
      (supportExtensionTopSection S M n W.unop
        ((neighborhoodQuotientSectionsDiagram S M n).map f s)) =
    Q.val.presheaf.map
      (homOfLE (le_top : supportExtensionCover S W.unop b ≤ ⊤)).op
      (supportExtensionTopSection S M n V.unop s)
  refine (supportExtensionTopSection_restrict S M n W.unop
    ((neighborhoodQuotientSectionsDiagram S M n).map f s) b).trans ?_
  cases b
  · change Q.val.presheaf.map
        ((homOfLE (show W.unop.val ≤ V.unop.val from f.unop.le)).op) s =
      Q.val.presheaf.map (homOfLE le_top).op
        (supportExtensionTopSection S M n V.unop s)
    have h := congrArg
      (fun t ↦ Q.val.presheaf.map
        ((homOfLE (show W.unop.val ≤ V.unop.val from f.unop.le)).op) t)
      (supportExtensionTopSection_restrict S M n V.unop s false)
    have hc := ConcreteCategory.congr_hom
      (Q.val.presheaf.map_comp
        (homOfLE (le_top : V.unop.val ≤ ⊤)).op
        (homOfLE (show W.unop.val ≤ V.unop.val from f.unop.le)).op)
      (supportExtensionTopSection S M n V.unop s)
    exact (hc.trans h).symm
  · exact (supportExtensionTopSection_restrict S M n V.unop s true).symm

/-- Global quotient sections form a cocone over quotient sections on neighborhoods. -/
noncomputable def neighborhoodQuotientSectionsCocone (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) :
    Cocone (neighborhoodQuotientSectionsDiagram S M n) where
  pt :=
    (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
      (idealOnOpen S).toSubobject M n).sections
  ι :=
    { app := fun V ↦ supportedSectionExtension S M n V.unop
      naturality := fun _ _ f ↦ supportedSectionExtension_naturality S M n f }

/-- The canonical map from the colimit of quotient sections on neighborhoods to global quotient
sections. -/
noncomputable def neighborhoodQuotientSectionsToSections
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) (n : ℕ) :
    colimit (neighborhoodQuotientSectionsDiagram S M n) ⟶
      (SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.stage.{u, u, u}
        (idealOnOpen S).toSubobject M n).sections :=
  colimit.desc (neighborhoodQuotientSectionsDiagram S M n)
    (neighborhoodQuotientSectionsCocone S M n)

/-- The colimit-to-global-section map agrees with supported extension on each neighborhood. -/
theorem neighborhoodQuotientSectionsToSections_fac
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) (n : ℕ)
    (V : (OpenNeighborhoods S)ᵒᵖ) :
    colimit.ι (neighborhoodQuotientSectionsDiagram S M n) V ≫
        neighborhoodQuotientSectionsToSections S M n =
      supportedSectionExtension S M n V.unop := by
  exact colimit.ι_desc (neighborhoodQuotientSectionsCocone S M n) V

/-- At a positive stage, the neighborhood quotient colimit maps to the corresponding global
quotient sections. -/
noncomputable def positiveNeighborhoodToPositiveSectionsApp
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) (n : ℕ) :
    (positiveNeighborhoodSectionsSystem S M).obj (op n) ⟶
      (Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M).obj (op n) :=
  eqToHom (positiveNeighborhoodSectionsSystem_obj S M n) ≫
    neighborhoodQuotientSectionsToSections S M (n + 1) ≫
      eqToHom (Scheme.CoherentCompletion.positiveSectionsSystem_obj
        (idealOnOpen S) M n).symm

/-- The stagewise neighborhood-to-global maps commute with ideal-power transitions. -/
theorem positiveNeighborhoodToPositiveSections_naturality
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) (n : ℕ) :
    (positiveNeighborhoodSectionsSystem S M).map
          (homOfLE (Nat.le_add_right n 1)).op ≫
        positiveNeighborhoodToPositiveSectionsApp S M n =
      positiveNeighborhoodToPositiveSectionsApp S M (n + 1) ≫
        (Scheme.CoherentCompletion.positiveSectionsSystem
          (idealOnOpen S) M).map (homOfLE (Nat.le_add_right n 1)).op := sorry

/-- The canonical natural transformation from neighborhood-colimit quotient sections to global
quotient sections. -/
noncomputable def positiveNeighborhoodToPositiveSections
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) :
    positiveNeighborhoodSectionsSystem S M ⟶
      Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M :=
  NatTrans.ofOpSequence (positiveNeighborhoodToPositiveSectionsApp S M)
    (positiveNeighborhoodToPositiveSections_naturality S M)

/-- The component of the neighborhood-to-global natural transformation is supported extension. -/
theorem positiveNeighborhoodToPositiveSections_app
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) (n : ℕ) :
    (positiveNeighborhoodToPositiveSections S M).app (op n) =
      positiveNeighborhoodToPositiveSectionsApp S M n := by
  rfl

/-- Supported ideal-power quotients identify the neighborhood-colimit and global-section inverse
systems. -/
theorem positiveNeighborhoodToPositiveSections_isIso
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules) :
    IsIso (positiveNeighborhoodToPositiveSections S M) := sorry

/-- The limiting cone obtained by applying supported extension to the canonical neighborhood
limit cone. -/
noncomputable def positiveSectionsLimitCone (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) :
    Cone (Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M) where
  pt := limit (positiveNeighborhoodSectionsSystem S M)
  π := (limit.cone (positiveNeighborhoodSectionsSystem S M)).π ≫
    positiveNeighborhoodToPositiveSections S M

/-- The map on inverse limits induced by supported extension at every ideal-power stage. -/
noncomputable def positiveSectionsLimitMap (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) :
    limit (positiveNeighborhoodSectionsSystem S M) ⟶
      limit (Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M) :=
  limit.lift (Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M)
    (positiveSectionsLimitCone S M)

/-- Every projection of the induced limit map is the corresponding supported-extension map. -/
theorem positiveSectionsLimitMap_fac (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) :
    positiveSectionsLimitMap S M ≫
        limit.π (Scheme.CoherentCompletion.positiveSectionsSystem
          (idealOnOpen S) M) (op n) =
      limit.π (positiveNeighborhoodSectionsSystem S M) (op n) ≫
      positiveNeighborhoodToPositiveSectionsApp S M n := by
  exact limit.lift_π (positiveSectionsLimitCone S M) (op n)

/-- The canonical map from sections on neighborhoods of the closed fiber to the inverse limit of
global sections of the positive ideal-power quotients. -/
noncomputable def globalNeighborhoodComparison (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) :
    colimit (neighborhoodSectionsDiagram S M) ⟶
      limit (Scheme.CoherentCompletion.positiveSectionsSystem (idealOnOpen S) M) :=
  neighborhoodComparison S M ≫ positiveSectionsLimitMap S M

/-- Every projection of the global-section comparison is quotient projection on neighborhoods
followed by supported extension. -/
theorem globalNeighborhoodComparison_fac (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) (n : ℕ) :
    globalNeighborhoodComparison S M ≫
        limit.π (Scheme.CoherentCompletion.positiveSectionsSystem
          (idealOnOpen S) M) (op n) =
      neighborhoodSectionsProjection S M n ≫
        positiveNeighborhoodToPositiveSectionsApp S M n := by
  calc
    globalNeighborhoodComparison S M ≫
        limit.π (Scheme.CoherentCompletion.positiveSectionsSystem
          (idealOnOpen S) M) (op n) =
      neighborhoodComparison S M ≫
        (positiveSectionsLimitMap S M ≫
          limit.π (Scheme.CoherentCompletion.positiveSectionsSystem
            (idealOnOpen S) M) (op n)) := by
      simp only [globalNeighborhoodComparison, Category.assoc]
    _ = neighborhoodComparison S M ≫
        (limit.π (positiveNeighborhoodSectionsSystem S M) (op n) ≫
          positiveNeighborhoodToPositiveSectionsApp S M n) := by
      rw [positiveSectionsLimitMap_fac]
    _ = (neighborhoodComparison S M ≫
        limit.π (positiveNeighborhoodSectionsSystem S M) (op n)) ≫
          positiveNeighborhoodToPositiveSectionsApp S M n := by
      rw [Category.assoc]
    _ = neighborhoodSectionsProjection S M n ≫
        positiveNeighborhoodToPositiveSectionsApp S M n := by
      exact congrArg (fun k ↦ k ≫
        positiveNeighborhoodToPositiveSectionsApp S M n)
        (neighborhoodComparison_fac S M n)

end AlgebraicGeometry.AffineAlgebraizationSetup
