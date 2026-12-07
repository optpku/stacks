module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Restriction
public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Sheaves.OpenCover.Gluing

/-!
# Descent data for sheaves of modules on an open family

This module specializes the neutral `C`-valued open-family formalism to sheaves of modules over a
ring sheaf.  It owns the module-linear overlap cocycle, realization predicate, and the canonical
`ModuleSheafOpenCover.Gluing` category.  Covering hypotheses occur only in descent constructions,
not in the local compatibility datum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open CategoryTheory.Presheaf
open TopologicalSpace.Opens
open SheafOfModules.OpenSubset.Restriction

noncomputable section

universe w u

section

variable {X : TopCat.{w}} {ι : Type u} {U : ι → Opens X}

namespace ModuleSheafOpenCover

variable (𝒪 : TopCat.Sheaf RingCat X)

/-- The overlap comparison from the first local module to the second on a triple intersection. -/
abbrev moduleTripleOverlapHom12
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j))
    (i j k : ι) :
    (toTripleFirst 𝒪 (U i) (U j) (U k)).obj (localSheaf i) ⟶
      (toTripleSecond 𝒪 (U i) (U j) (U k)).obj (localSheaf j) :=
  ((firstViaLeftIso 𝒪 (U i) (U j) (U k)).hom.app (localSheaf i)) ≫
    ((overlapToTripleLeft 𝒪 (U i) (U j) (U k)).mapIso
      (overlapIso i j)).hom ≫
    ((secondViaLeftIso 𝒪 (U i) (U j) (U k)).inv.app (localSheaf j))

/-- The overlap comparison from the second local module to the third on a triple intersection. -/
abbrev moduleTripleOverlapHom23
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j))
    (i j k : ι) :
    (toTripleSecond 𝒪 (U i) (U j) (U k)).obj (localSheaf j) ⟶
      (toTripleThird 𝒪 (U i) (U j) (U k)).obj (localSheaf k) :=
  ((secondViaCenterIso 𝒪 (U i) (U j) (U k)).hom.app (localSheaf j)) ≫
    ((overlapToTripleCenter 𝒪 (U i) (U j) (U k)).mapIso
      (overlapIso j k)).hom ≫
    ((thirdViaCenterIso 𝒪 (U i) (U j) (U k)).inv.app (localSheaf k))

/-- The overlap comparison from the first local module to the third on a triple intersection. -/
abbrev moduleTripleOverlapHom13
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j))
    (i j k : ι) :
    (toTripleFirst 𝒪 (U i) (U j) (U k)).obj (localSheaf i) ⟶
      (toTripleThird 𝒪 (U i) (U j) (U k)).obj (localSheaf k) :=
  ((firstViaOuterIso 𝒪 (U i) (U j) (U k)).hom.app (localSheaf i)) ≫
    ((overlapToTripleOuter 𝒪 (U i) (U j) (U k)).mapIso
      (overlapIso i k)).hom ≫
    ((thirdViaOuterIso 𝒪 (U i) (U j) (U k)).inv.app (localSheaf k))

/-- The intrinsic cocycle condition for pairwise overlap isomorphisms of sheaves of modules:
on each triple overlap, the comparison from the first chart to the third is the composite through
the second chart. -/
def CocycleCondition (U : ι → Opens X)
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j)) :
    Prop :=
  ∀ i j k : ι,
    moduleTripleOverlapHom12 𝒪 localSheaf overlapIso i j k ≫
        moduleTripleOverlapHom23 𝒪 localSheaf overlapIso i j k =
      moduleTripleOverlapHom13 𝒪 localSheaf overlapIso i j k

/-- An intrinsic module cocycle induces the cocycle of the underlying additive sheaves. -/
theorem CocycleCondition.toAdditive
    {𝒪 : TopCat.Sheaf RingCat X} {U : ι → Opens X}
    {localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i)}
    {overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j)}
    (cocycle : CocycleCondition 𝒪 U localSheaf overlapIso) :
    TopCat.Sheaf.OpenCover.CocycleCondition (C := AddCommGrpCat.{w}) U
    (fun i ↦ (SheafOfModules.toSheaf (𝒪 |_ U i)).obj (localSheaf i))
    (fun i j ↦
      toAddCommGrpToPairLeftIso 𝒪 (U i) (U j) (localSheaf i) ≪≫
        ((SheafOfModules.toSheaf (𝒪 |_ (U i ⊓ U j))).mapIso (overlapIso i j)) ≪≫
        (toAddCommGrpToPairRightIso 𝒪 (U i) (U j) (localSheaf j)).symm) := sorry

variable {𝒪 : TopCat.Sheaf RingCat X} {U : ι → Opens X}

/-- The left comparison induced on an overlap by a family of local realization isomorphisms. -/
abbrev realizationLeftHom
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (ℱ : SheafOfModules 𝒪)
    (φ : ∀ i : ι, (functor (U i) 𝒪).obj ℱ ≅ localSheaf i)
    (i j : ι) :
    (functor (U i ⊓ U j) 𝒪).obj ℱ ⟶
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) :=
  ((toPairViaLeftIso 𝒪 (U i) (U j)).hom.app ℱ) ≫
    ((toPairLeft 𝒪 (U i) (U j)).mapIso (φ i)).hom

/-- The right comparison induced on an overlap by a family of local realization isomorphisms. -/
abbrev realizationRightHom
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (ℱ : SheafOfModules 𝒪)
    (φ : ∀ i : ι, (functor (U i) 𝒪).obj ℱ ≅ localSheaf i)
    (i j : ι) :
    (functor (U i ⊓ U j) 𝒪).obj ℱ ⟶
      (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j) :=
  ((toPairViaRightIso 𝒪 (U i) (U j)).hom.app ℱ) ≫
    ((toPairRight 𝒪 (U i) (U j)).mapIso (φ j)).hom

/-- A sheaf of `𝒪`-modules realizes a module gluing datum if its restrictions recover the given
local module sheaves and the induced overlap comparisons agree with the prescribed overlap
isomorphisms in the categories of sheaves of `𝒪`-modules. -/
def Realizes
    (U : ι → Opens X)
    (localSheaf : ∀ i : ι, SheafOfModules (𝒪 |_ U i))
    (overlapIso : ∀ i j : ι,
      (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
        (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j))
    (ℱ : SheafOfModules 𝒪) : Prop :=
  ∃ φ : ∀ i : ι, (functor (U i) 𝒪).obj ℱ ≅ localSheaf i,
    ∀ i j : ι,
      realizationLeftHom localSheaf ℱ φ i j ≫ (overlapIso i j).hom =
        realizationRightHom localSheaf ℱ φ i j

end ModuleSheafOpenCover

namespace ModuleSheafOpenCover

variable {𝒪 : TopCat.Sheaf RingCat.{w} X}
variable {U : ι → Opens X}

/-- Module-linear descent data on an indexed family of open subsets.  The datum is local and does
not require that the family cover the ambient space. -/
structure Gluing (𝒪 : TopCat.Sheaf RingCat.{w} X) (U : ι → Opens X) where
  /-- The local module sheaf on each member of the family. -/
  localSheaf : ∀ i, SheafOfModules (𝒪 |_ U i)
  /-- The module-linear identification on each pairwise intersection. -/
  overlapIso : ∀ i j,
    (toPairLeft 𝒪 (U i) (U j)).obj (localSheaf i) ≅
      (toPairRight 𝒪 (U i) (U j)).obj (localSheaf j)
  /-- The overlap identifications satisfy the module cocycle condition on triple intersections. -/
  cocycle : CocycleCondition 𝒪 U localSheaf overlapIso

namespace Gluing

/-- A morphism of module-sheaf gluing data is a compatible family of local module-sheaf
morphisms. -/
@[ext] structure Hom (A B : Gluing 𝒪 U) where
  /-- The module-sheaf morphism on each member of the open family. -/
  hom : ∀ i, A.localSheaf i ⟶ B.localSheaf i
  /-- The local morphisms commute with the prescribed overlap isomorphisms. -/
  comm : ∀ i j,
    (toPairLeft 𝒪 (U i) (U j)).map (hom i) ≫
        (B.overlapIso i j).hom =
      (A.overlapIso i j).hom ≫
        (toPairRight 𝒪 (U i) (U j)).map (hom j)

/-- Identity local morphisms commute with every module overlap isomorphism. -/
theorem id_comm (A : Gluing 𝒪 U) :
    ∀ i j,
      (toPairLeft 𝒪 (U i) (U j)).map
          (𝟙 (A.localSheaf i)) ≫
          (A.overlapIso i j).hom =
        (A.overlapIso i j).hom ≫
          (toPairRight 𝒪 (U i) (U j)).map
            (𝟙 (A.localSheaf j)) := by
  intro i j
  simp

/-- The identity morphism of module-sheaf gluing data. -/
def id (A : Gluing 𝒪 U) : Hom A A where
  hom i := 𝟙 (A.localSheaf i)
  comm := id_comm A

/-- Morphisms of module-sheaf gluing data are determined by their local components. -/
@[ext] theorem hom_ext {A B : Gluing 𝒪 U} {f g : Hom A B}
    (h : ∀ i, f.hom i = g.hom i) : f = g := by
  exact Hom.ext (funext h)

/-- Componentwise composites of compatible module-sheaf morphisms remain compatible on
overlaps. -/
theorem comp_comm {A B D : Gluing 𝒪 U} (f : Hom A B) (g : Hom B D) :
    ∀ i j,
      (toPairLeft 𝒪 (U i) (U j)).map
          (f.hom i ≫ g.hom i) ≫
          (D.overlapIso i j).hom =
        (A.overlapIso i j).hom ≫
          (toPairRight 𝒪 (U i) (U j)).map
            (f.hom j ≫ g.hom j) := by
  intro i j
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm i j,
    ← Category.assoc, f.comm i j, Category.assoc]

/-- Composition of morphisms of module-sheaf gluing data. -/
def comp {A B D : Gluing 𝒪 U} (f : Hom A B) (g : Hom B D) : Hom A D where
  hom i := f.hom i ≫ g.hom i
  comm := comp_comm f g

/-- Left identity for componentwise composition of module-sheaf gluing morphisms. -/
theorem id_comp {A B : Gluing 𝒪 U} (f : Hom A B) :
    comp (id A) f = f := by
  apply hom_ext
  intro i
  exact Category.id_comp (f.hom i)

/-- Right identity for componentwise composition of module-sheaf gluing morphisms. -/
theorem comp_id {A B : Gluing 𝒪 U} (f : Hom A B) :
    comp f (id B) = f := by
  apply hom_ext
  intro i
  exact Category.comp_id (f.hom i)

/-- Associativity of componentwise composition of module-sheaf gluing morphisms. -/
theorem assoc {A B D E : Gluing 𝒪 U}
    (f : Hom A B) (g : Hom B D) (h : Hom D E) :
    comp (comp f g) h = comp f (comp g h) := by
  apply hom_ext
  intro i
  exact Category.assoc (f.hom i) (g.hom i) (h.hom i)

/-- Module-sheaf gluing data form a category under compatible local morphisms. -/
instance : Category (Gluing 𝒪 U) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

/-- A global module sheaf realizes gluing data when its restrictions recover the local module
sheaves and prescribed overlap maps. -/
abbrev Realizes (data : Gluing 𝒪 U) (ℱ : SheafOfModules 𝒪) : Prop :=
  ModuleSheafOpenCover.Realizes U data.localSheaf data.overlapIso ℱ

/-- Forget module structure in a module-sheaf gluing datum, yielding its additive-sheaf gluing
datum. -/
noncomputable def toAdditive (data : Gluing 𝒪 U) :
    TopCat.Sheaf.OpenCover.Gluing (C := AddCommGrpCat.{w}) U where
  localSheaf i := (SheafOfModules.toSheaf (𝒪 |_ U i)).obj (data.localSheaf i)
  overlapIso i j :=
    toAddCommGrpToPairLeftIso 𝒪 (U i) (U j) (data.localSheaf i) ≪≫
      ((SheafOfModules.toSheaf (𝒪 |_ (U i ⊓ U j))).mapIso (data.overlapIso i j)) ≪≫
      (toAddCommGrpToPairRightIso 𝒪 (U i) (U j) (data.localSheaf j)).symm
  cocycle := CocycleCondition.toAdditive data.cocycle

/-- The canonical module-linear overlap isomorphism obtained by restricting one global module
sheaf through two members of an open family. -/
noncomputable def overlapIsoOfSheaf (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) (i j : ι) (ℱ : SheafOfModules 𝒪) :
    (toPairLeft 𝒪 (U i) (U j)).obj
        ((functor (U i) 𝒪).obj ℱ) ≅
      (toPairRight 𝒪 (U i) (U j)).obj
        ((functor (U j) 𝒪).obj ℱ) :=
  ((toPairViaLeftIso 𝒪 (U i) (U j)).app ℱ).symm ≪≫
    (toPairViaRightIso 𝒪 (U i) (U j)).app ℱ

section RestrictionCoherence

open CategoryTheory.Functor TopCat.Opens.Subspace
open TopCat.Sheaf.OpenSubset.Restriction

section Transport
variable {C D E : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {L : GrothendieckTopology E} {F : C ⥤ D} {G : D ⥤ E}
  [F.IsContinuous J K] [G.IsContinuous K L] [(F ⋙ G).IsContinuous J L]
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}} {T : Sheaf L RingCat.{w}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat K L).obj T)
  (θ : S ⟶ ((F ⋙ G).sheafPushforwardContinuous RingCat J L).obj T)
  [(SheafOfModules.pushforward.{w} φ).IsRightAdjoint]
  [(SheafOfModules.pushforward.{w} ψ).IsRightAdjoint]
  [(SheafOfModules.pushforward.{w} θ).IsRightAdjoint]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transporting the scalar map in a pullback comparison transports its right-adjoint mate. -/
theorem pullbackComp_transport
    (e : φ ≫ (F.sheafPushforwardContinuous RingCat J K).map ψ = θ) :
    SheafOfModules.pullbackComp φ ψ ≪≫
        eqToIso (congrArg (fun f ↦ SheafOfModules.pullback.{w} f) e) =
      Adjunction.leftAdjointCompIso
        (SheafOfModules.pullbackPushforwardAdjunction φ)
        (SheafOfModules.pullbackPushforwardAdjunction ψ)
        (SheafOfModules.pullbackPushforwardAdjunction θ)
        (SheafOfModules.pushforwardComp φ ψ ≪≫ SheafOfModules.pushforwardCongr e) := by
  subst θ
  rfl
end Transport

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Ambient and internal restriction comparisons satisfy the associativity square. -/
theorem ambientRestrictionCompIso_assoc {X : TopCat.{w}} (𝒪 : TopCat.Sheaf RingCat.{w} X)
    {T W U : Opens X} (hTW : T ≤ W) (hWU : W ≤ U) :
    isoWhiskerLeft (functor U 𝒪) (compIso 𝒪 hTW hWU) ≪≫
        ambientCompIso 𝒪 (hTW.trans hWU) =
      (associator _ _ _).symm ≪≫
        isoWhiskerRight (ambientCompIso 𝒪 hWU) (restrict 𝒪 hTW) ≪≫
        ambientCompIso 𝒪 hTW := by
  have h₁ := pullbackComp_transport (toPushforward 𝒪 hWU) (toPushforward 𝒪 hTW)
    (toPushforward 𝒪 (hTW.trans hWU)) (toPushforward_comp 𝒪 hTW hWU)
  have h₂ := pullbackComp_transport
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪)
    (toPushforward 𝒪 (hTW.trans hWU))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion T)).unit.app 𝒪)
    (toPushforward_comp_inclusion 𝒪 (hTW.trans hWU))
  have h₃ := pullbackComp_transport
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪)
    (toPushforward 𝒪 hWU)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion W)).unit.app 𝒪)
    (toPushforward_comp_inclusion 𝒪 hWU)
  have h₄ := pullbackComp_transport
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion W)).unit.app 𝒪)
    (toPushforward 𝒪 hTW)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat (inclusion T)).unit.app 𝒪)
    (toPushforward_comp_inclusion 𝒪 hTW)
  simp only [compIso, ambientCompIso]
  erw [h₁, h₂, h₃, h₄]
  apply Adjunction.leftAdjointCompIso_assoc
  ext M V x
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting an ambient overlap comparison gives the direct comparison on the smaller open. -/
theorem restrict_ambientOverlapHom {X : TopCat.{w}} (𝒪 : TopCat.Sheaf RingCat.{w} X)
    {T P A B : Opens X} (hTP : T ≤ P) (hPA : P ≤ A) (hPB : P ≤ B)
    (M : SheafOfModules 𝒪) :
    (compIso 𝒪 hTP hPA).inv.app ((functor A 𝒪).obj M) ≫
        (restrict 𝒪 hTP).map
          ((ambientCompIso 𝒪 hPA).hom.app M ≫ (ambientCompIso 𝒪 hPB).inv.app M) ≫
        (compIso 𝒪 hTP hPB).hom.app ((functor B 𝒪).obj M) =
      (ambientCompIso 𝒪 (hTP.trans hPA)).hom.app M ≫
        (ambientCompIso 𝒪 (hTP.trans hPB)).inv.app M := by
  let R := restrict 𝒪 hTP
  let cA := (compIso 𝒪 hTP hPA).app ((functor A 𝒪).obj M)
  let cB := (compIso 𝒪 hTP hPB).app ((functor B 𝒪).obj M)
  let aA := (ambientCompIso 𝒪 hPA).app M
  let aB := (ambientCompIso 𝒪 hPB).app M
  let dA := (ambientCompIso 𝒪 (hTP.trans hPA)).app M
  let dB := (ambientCompIso 𝒪 (hTP.trans hPB)).app M
  let t := (ambientCompIso 𝒪 hTP).app M
  have hA : cA.hom ≫ dA.hom = R.map aA.hom ≫ t.hom := by
    simpa [cA, dA, R, aA, t] using
      congrArg (fun e ↦ e.hom.app M) (ambientRestrictionCompIso_assoc 𝒪 hTP hPA)
  have hB : cB.hom ≫ dB.hom = R.map aB.hom ≫ t.hom := by
    simpa [cB, dB, R, aB, t] using
      congrArg (fun e ↦ e.hom.app M) (ambientRestrictionCompIso_assoc 𝒪 hTP hPB)
  have eA : cA.inv ≫ R.map aA.hom = dA.hom ≫ t.inv := by
    apply (cA.inv_comp_eq).2
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hA.symm
  have eB : R.map aB.inv ≫ cB.hom = t.hom ≫ dB.inv := by
    apply ((R.mapIso aB).inv_comp_eq).2
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hB
  change cA.inv ≫ R.map (aA.hom ≫ aB.inv) ≫ cB.hom = dA.hom ≫ dB.inv
  calc
    _ = (cA.inv ≫ R.map aA.hom) ≫ (R.map aB.inv ≫ cB.hom) := by
      simp [Category.assoc]
    _ = (dA.hom ≫ t.inv) ≫ (t.hom ≫ dB.inv) := by rw [eA, eB]
    _ = _ := by simp [Category.assoc]

end RestrictionCoherence

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical module overlap isomorphisms of a global module sheaf satisfy the
triple-overlap cocycle condition. -/
theorem overlapIsoOfSheaf_cocycle (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) (ℱ : SheafOfModules 𝒪) :
    CocycleCondition 𝒪 U
      (fun i ↦ (functor (U i) 𝒪).obj ℱ)
      (fun i j ↦ overlapIsoOfSheaf 𝒪 U i j ℱ) := by
  intro i j k
  simp only [ModuleSheafOpenCover.moduleTripleOverlapHom12,
    ModuleSheafOpenCover.moduleTripleOverlapHom23,
    ModuleSheafOpenCover.moduleTripleOverlapHom13,
    ModuleSheafOpenCover.Gluing.overlapIsoOfSheaf,
    firstViaLeftIso, secondViaLeftIso, secondViaCenterIso, thirdViaCenterIso,
    firstViaOuterIso, thirdViaOuterIso, toPairViaLeftIso, toPairViaRightIso,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv]
  rw [restrict_ambientOverlapHom, restrict_ambientOverlapHom, restrict_ambientOverlapHom]
  simp [Category.assoc]

/-- The module gluing datum obtained by restricting a global module sheaf to an arbitrary open
family. -/
noncomputable def ofSheaf (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) (ℱ : SheafOfModules 𝒪) : Gluing 𝒪 U where
  localSheaf i := (functor (U i) 𝒪).obj ℱ
  overlapIso i j := overlapIsoOfSheaf 𝒪 U i j ℱ
  cocycle := overlapIsoOfSheaf_cocycle 𝒪 U ℱ

set_option backward.isDefEq.respectTransparency false in
/-- The module gluing datum obtained by restriction is realized by the original global module
sheaf. -/
theorem ofSheaf_realizes (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) (ℱ : SheafOfModules 𝒪) :
    (ofSheaf 𝒪 U ℱ).Realizes ℱ := by
  refine ⟨fun i ↦ Iso.refl _, ?_⟩
  intro i j
  let L := toPairLeft 𝒪 (U i) (U j)
  let R := toPairRight 𝒪 (U i) (U j)
  let e := (toPairViaLeftIso 𝒪 (U i) (U j)).app ℱ
  let e' := (toPairViaRightIso 𝒪 (U i) (U j)).app ℱ
  change (e.hom ≫ L.map (𝟙 _)) ≫ (e.inv ≫ e'.hom) = e'.hom ≫ R.map (𝟙 _)
  calc
    _ = e.hom ≫ (e.inv ≫ e'.hom) :=
      congrArg (fun k ↦ k ≫ (e.inv ≫ e'.hom))
        ((congrArg (fun k ↦ e.hom ≫ k) (L.map_id _)).trans
          (Category.comp_id e.hom))
    _ = e'.hom := e.hom_inv_id_assoc e'.hom
    _ = e'.hom ≫ R.map (𝟙 _) :=
      ((congrArg (fun k ↦ e'.hom ≫ k) (R.map_id _)).trans
        (Category.comp_id e'.hom)).symm

/-- Restriction of a global module-sheaf morphism is compatible with the canonical module
overlap isomorphisms. -/
theorem ofSheafMap_comm (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) {ℱ 𝒢 : SheafOfModules 𝒪} (η : ℱ ⟶ 𝒢) :
    ∀ i j,
      (toPairLeft 𝒪 (U i) (U j)).map
          ((functor (U i) 𝒪).map η) ≫
          (overlapIsoOfSheaf 𝒪 U i j 𝒢).hom =
        (overlapIsoOfSheaf 𝒪 U i j ℱ).hom ≫
          (toPairRight 𝒪 (U i) (U j)).map
            ((functor (U j) 𝒪).map η) := by
  intro i j
  change ((functor (U i) 𝒪 ⋙ toPairLeft 𝒪 (U i) (U j)).map η) ≫
      (toPairViaLeftIso 𝒪 (U i) (U j)).inv.app 𝒢 ≫
      (toPairViaRightIso 𝒪 (U i) (U j)).hom.app 𝒢 =
    ((toPairViaLeftIso 𝒪 (U i) (U j)).inv.app ℱ ≫
      (toPairViaRightIso 𝒪 (U i) (U j)).hom.app ℱ) ≫
      (functor (U j) 𝒪 ⋙ toPairRight 𝒪 (U i) (U j)).map η
  rw [← Category.assoc, (toPairViaLeftIso 𝒪 (U i) (U j)).inv.naturality η,
    Category.assoc, (toPairViaRightIso 𝒪 (U i) (U j)).hom.naturality η,
    Category.assoc]

/-- A global module-sheaf morphism restricts to a morphism of module gluing data. -/
def ofSheafMap (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) {ℱ 𝒢 : SheafOfModules 𝒪} (η : ℱ ⟶ 𝒢) :
    Hom (ofSheaf 𝒪 U ℱ) (ofSheaf 𝒪 U 𝒢) where
  hom i := (functor (U i) 𝒪).map η
  comm := ofSheafMap_comm 𝒪 U η

/-- Restriction of the identity module-sheaf morphism is the identity gluing morphism. -/
theorem ofSheafMap_id (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) (ℱ : SheafOfModules 𝒪) :
    ofSheafMap 𝒪 U (𝟙 ℱ) = 𝟙 (ofSheaf 𝒪 U ℱ) := by
  apply hom_ext
  intro i
  exact (functor (U i) 𝒪).map_id ℱ

/-- Restriction of a composite is the composite of the restricted module gluing morphisms. -/
theorem ofSheafMap_comp (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) {ℱ 𝒢 ℋ : SheafOfModules 𝒪} (η : ℱ ⟶ 𝒢) (θ : 𝒢 ⟶ ℋ) :
    ofSheafMap 𝒪 U (η ≫ θ) =
      comp (ofSheafMap 𝒪 U η) (ofSheafMap 𝒪 U θ) := by
  apply hom_ext
  intro i
  exact (functor (U i) 𝒪).map_comp η θ

/-- Restriction from global module sheaves to module gluing data on an arbitrary open family. -/
noncomputable def ofSheafFunctor (𝒪 : TopCat.Sheaf RingCat.{w} X)
    (U : ι → Opens X) : SheafOfModules 𝒪 ⥤ Gluing 𝒪 U where
  obj := ofSheaf 𝒪 U
  map := ofSheafMap 𝒪 U
  map_id := ofSheafMap_id 𝒪 U
  map_comp := ofSheafMap_comp 𝒪 U

/-- Every module-linear gluing datum on an open cover is realized by a sheaf of modules over
the ambient, possibly noncommutative ring sheaf. -/
theorem existsRealizingSheaf
    (data : Gluing 𝒪 U) (hU : IsOpenCover U) :
    ∃ sheaf : SheafOfModules 𝒪, data.Realizes sheaf := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of module sheaves to an open cover is essentially surjective onto module-linear
gluing data. -/
theorem ofSheafFunctor_essSurj
    (𝒪 : TopCat.Sheaf RingCat.{w} X) (U : ι → Opens X) (hU : IsOpenCover U) :
    (ofSheafFunctor 𝒪 U).EssSurj := by
  constructor
  intro data
  obtain ⟨ℱ, φ, hφ⟩ := existsRealizingSheaf data hU
  let f : Hom (ofSheaf 𝒪 U ℱ) data :=
    { hom := fun i ↦ (φ i).hom
      comm := by
        intro i j
        apply (cancel_epi ((toPairViaLeftIso 𝒪 (U i) (U j)).hom.app ℱ)).mp
        simpa [ofSheaf, overlapIsoOfSheaf, realizationLeftHom, realizationRightHom,
          Category.assoc] using hφ i j }
  let g : Hom data (ofSheaf 𝒪 U ℱ) :=
    { hom := fun i ↦ (φ i).inv
      comm := by
        intro i j
        apply (cancel_epi ((toPairLeft 𝒪 (U i) (U j)).map (φ i).hom)).mp
        rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, ← Category.assoc, f.comm i j, Category.assoc,
          ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] }
  refine ⟨ℱ, ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · apply hom_ext
    intro i
    exact (φ i).hom_inv_id
  · apply hom_ext
    intro i
    exact (φ i).inv_hom_id

/-- Restriction to an open cover is an equivalence between sheaves of modules over a possibly
noncommutative ring sheaf and module-linear gluing data. -/
theorem ofSheafFunctor_isEquivalence
    (𝒪 : TopCat.Sheaf RingCat.{w} X) (U : ι → Opens X) (hU : IsOpenCover U) :
    Functor.IsEquivalence (ofSheafFunctor 𝒪 U) := sorry

end Gluing

end ModuleSheafOpenCover

end
