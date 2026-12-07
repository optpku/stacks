module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of presentationwise naive cotangent complexes

A morphism between two composable presentations is a morphism of the three ring-sheaf terms.
This file first constructs the induced map on conormal modules sectionwise, then descends it
through module sheafification and extension of scalars.  This is the reusable data layer needed
for maps of presentationwise naive cotangent complexes.
-/

@[expose] public section

open CategoryTheory
open PresheafOfModules.DifferentialsConstruction

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable {A P B A' P' B' : Sheaf J CommRingCat.{w}}
variable {phi : A ⟶ P} {alpha : P ⟶ B}
variable {phi' : A' ⟶ P'} {alpha' : P' ⟶ B'}

/-- A morphism between two composable presentations `A ⟶ P ⟶ B` and
`A' ⟶ P' ⟶ B'`. -/
@[ext, stacks 08TY "morphism of presentations"]
structure Hom (phi : A ⟶ P) (alpha : P ⟶ B)
    (phi' : A' ⟶ P') (alpha' : P' ⟶ B') where
  /-- The morphism between the base ring sheaves. -/
  base : A ⟶ A'
  /-- The morphism between the presenting ring sheaves. -/
  middle : P ⟶ P'
  /-- The morphism between the presented ring sheaves. -/
  target : B ⟶ B'
  /-- The square formed by the base and presenting ring sheaves commutes. -/
  baseSq : CommSq base phi phi' middle
  /-- The square formed by the presenting and presented ring sheaves commutes. -/
  targetSq : CommSq middle alpha alpha' target

namespace Hom

/-- The upper square of the identity morphism of a presentation commutes. -/
theorem id_baseSq (phi : A ⟶ P) :
    CommSq (𝟙 A) phi phi (𝟙 P) := ⟨by simp⟩

/-- The lower square of the identity morphism of a presentation commutes. -/
theorem id_targetSq (alpha : P ⟶ B) :
    CommSq (𝟙 P) alpha alpha (𝟙 B) := ⟨by simp⟩

/-- The identity morphism of a composable presentation. -/
def id (phi : A ⟶ P) (alpha : P ⟶ B) :
    Hom phi alpha phi alpha where
  base := 𝟙 A
  middle := 𝟙 P
  target := 𝟙 B
  baseSq := id_baseSq phi
  targetSq := id_targetSq alpha

/-- The upper square of a composite of morphisms of presentations commutes. -/
theorem comp_baseSq
    {A'' P'' B'' : Sheaf J CommRingCat.{w}}
    {phi'' : A'' ⟶ P''} {alpha'' : P'' ⟶ B''}
    (f : Hom phi alpha phi' alpha')
    (g : Hom phi' alpha' phi'' alpha'') :
    CommSq (f.base ≫ g.base) phi phi'' (f.middle ≫ g.middle) := by
  refine ⟨?_⟩
  rw [Category.assoc, g.baseSq.w, ← Category.assoc, f.baseSq.w, Category.assoc]

/-- The lower square of a composite of morphisms of presentations commutes. -/
theorem comp_targetSq
    {A'' P'' B'' : Sheaf J CommRingCat.{w}}
    {phi'' : A'' ⟶ P''} {alpha'' : P'' ⟶ B''}
    (f : Hom phi alpha phi' alpha')
    (g : Hom phi' alpha' phi'' alpha'') :
    CommSq (f.middle ≫ g.middle) alpha alpha'' (f.target ≫ g.target) := by
  refine ⟨?_⟩
  rw [Category.assoc, g.targetSq.w, ← Category.assoc, f.targetSq.w, Category.assoc]

/-- Composition of morphisms of composable presentations. -/
def comp
    {A'' P'' B'' : Sheaf J CommRingCat.{w}}
    {phi'' : A'' ⟶ P''} {alpha'' : P'' ⟶ B''}
    (f : Hom phi alpha phi' alpha')
    (g : Hom phi' alpha' phi'' alpha'') :
    Hom phi alpha phi'' alpha'' where
  base := f.base ≫ g.base
  middle := f.middle ≫ g.middle
  target := f.target ≫ g.target
  baseSq := comp_baseSq f g
  targetSq := comp_targetSq f g

/-- The two commutativity relations defining a morphism of composable presentations. -/
theorem commutes (f : Hom phi alpha phi' alpha') :
    f.base ≫ phi' = phi ≫ f.middle ∧
      f.middle ≫ alpha' = alpha ≫ f.target := ⟨f.baseSq.w, f.targetSq.w⟩

/-- Right composition with the identity morphism of a presentation is trivial. -/
theorem comp_id (f : Hom phi alpha phi' alpha') :
    f.comp (id phi' alpha') = f := by
  ext <;> simp [comp, id]

/-- Left composition with the identity morphism of a presentation is trivial. -/
theorem id_comp (f : Hom phi alpha phi' alpha') :
    (id phi alpha).comp f = f := by
  ext <;> simp [comp, id]

namespace Conormal

/-- A morphism of presentations sends the source kernel ideal into the target kernel ideal on
every object of the site. -/
theorem ideal_le_comap
    (f : Hom phi alpha phi' alpha') (U : Cᵒᵖ) :
    conormalIdeal alpha U ≤
      (conormalIdeal alpha' U).comap ((f.middle.hom.app U).hom) := by
  intro x hx
  have h := congrArg (fun k ↦ k.hom.app U x) f.targetSq.w
  change alpha'.hom.app U (f.middle.hom.app U x) = 0
  exact h.trans ((congrArg (f.target.hom.app U) hx).trans (map_zero _))

/-- The sectionwise map `Ker(alpha) / Ker(alpha)^2 ⟶ Ker(alpha') / Ker(alpha')^2` induced by a
morphism of presentations.  Its codomain is restricted along the middle ring map. -/
noncomputable abbrev app
    (f : Hom phi alpha phi' alpha') (U : Cᵒᵖ) :
    conormalObj alpha U ⟶
      (ModuleCat.restrictScalars ((f.middle.hom.app U).hom)).obj
        (conormalObj alpha' U) :=
  ConcreteCategory.ofHom (C := ModuleCat (P.obj.obj U))
    (@Ideal.mapCotangent
      (P.obj.obj U) _ (P.obj.obj U) (P'.obj.obj U) _ _
      (Algebra.id (P.obj.obj U)) ((f.middle.hom.app U).hom.toAlgebra)
      (conormalIdeal alpha U) (conormalIdeal alpha' U)
      (@Algebra.ofId (P.obj.obj U) (P'.obj.obj U) _ _
        ((f.middle.hom.app U).hom.toAlgebra))
      (ideal_le_comap f U))

/-- On cotangent generators, the sectionwise conormal map applies the middle ring map to a
representative of the kernel ideal. -/
theorem app_toCotangent
    (f : Hom phi alpha phi' alpha') (U : Cᵒᵖ)
    (x : conormalIdeal alpha U) :
    app f U ((conormalIdeal alpha U).toCotangent x) =
      (conormalIdeal alpha' U).toCotangent
        ⟨(f.middle.hom.app U).hom x, ideal_le_comap f U x.2⟩ := rfl


/-- The sectionwise conormal maps commute with restriction in the site. -/
theorem app_naturality
    (f : Hom phi alpha phi' alpha') {U V : Cᵒᵖ} (i : U ⟶ V) :
    (conormalPresheaf alpha).map i ≫
        (ModuleCat.restrictScalars (((ringSheaf J P).obj.map i).hom)).map
          (app f V) =
      app f U ≫
        ((PresheafOfModules.restrictScalars (ringSheafMap f.middle).hom).obj
          (conormalPresheaf alpha')).map i := by
  ext x
  obtain ⟨x, rfl⟩ := (conormalIdeal alpha U).toCotangent_surjective x
  change (conormalIdeal alpha' V).toCotangent _ =
    (conormalIdeal alpha' V).toCotangent _
  apply congrArg (conormalIdeal alpha' V).toCotangent
  apply Subtype.ext
  exact CategoryTheory.congr_fun (f.middle.hom.naturality i) x.1

/-- The morphism of conormal presheaves induced by a morphism of presentations. -/
@[stacks 08TY "conormal presheaf map"]
noncomputable def presheafMap
    (f : Hom phi alpha phi' alpha') :
    conormalPresheaf alpha ⟶
      (PresheafOfModules.restrictScalars (ringSheafMap f.middle).hom).obj
        (conormalPresheaf alpha') where
  app U := app f U
  naturality i := app_naturality f i


/-- The sheafified conormal map, still viewed over the source presenting ring sheaf. -/
@[stacks 08TY "conormal sheaf map"]
noncomputable def overMiddle
    (f : Hom phi alpha phi' alpha') :
    conormalSourceOverSource alpha ⟶
      (restrictionAlong f.middle).obj (conormalSourceOverSource alpha') :=
  ModuleSheafification.mapToRestriction f.middle (presheafMap f)

end Conormal


/-- The lower square of a morphism of presentations remains commutative after forgetting
commutativity. -/
theorem targetSq_forget
    (f : Hom phi alpha phi' alpha') :
    ringSheafMap (alpha ≫ f.target) =
      ringSheafMap f.middle ≫ ringSheafMap alpha' := by
  rw [← ringSheafMap_comp, f.targetSq.w]

/-- The two ways of restricting a module from the target presented ring to the source
presenting ring are canonically isomorphic. -/
noncomputable def restrictionIso
    (f : Hom phi alpha phi' alpha') :
    restrictionAlong alpha' ⋙ restrictionAlong f.middle ≅
      restrictionAlong f.target ⋙ restrictionAlong alpha :=
  (SheafOfModules.Restriction.compIso'
      (ringSheafMap f.middle) (ringSheafMap alpha')
      (ringSheafMap (alpha ≫ f.target)) (targetSq_forget f)).trans
    (SheafOfModules.Restriction.compIso'
      (ringSheafMap alpha) (ringSheafMap f.target)
      (ringSheafMap (alpha ≫ f.target))
      (SheafOfModules.RingedSite.ringSheafMap_comp alpha f.target)).symm

/-- Extend a map over the middle ring sheaves to a map over the presented target ring sheaves.
The construction uses only the two extension-restriction adjunctions and restriction coherence. -/
@[stacks 08TY "extension of a presentation map"]
noncomputable def extend
    (f : Hom phi alpha phi' alpha')
    {M : SheafOfModules (ringSheaf J P)}
    {M' : SheafOfModules (ringSheaf J P')}
    (g : M ⟶ (restrictionAlong f.middle).obj M') :
    (extendAlong f.target).obj ((extendAlong alpha).obj M) ⟶
      (extendAlong alpha').obj M' :=
  ((extendRestrictAdj f.target).homEquiv _ _).symm
    (((extendRestrictAdj alpha).homEquiv _ _).symm
      (g ≫
        (restrictionAlong f.middle).map
          ((extendRestrictAdj alpha').unit.app M') ≫
        (restrictionIso f).hom.app ((extendAlong alpha').obj M')))

namespace Conormal

/-- The map on degree `-1` conormal terms induced by a morphism of presentations. -/
@[stacks 08TY "conormal term map"]
noncomputable def map
    (f : Hom phi alpha phi' alpha') :
    (extendAlong f.target).obj (conormalSource alpha) ⟶
      conormalSource alpha' :=
  extend f (overMiddle f)

end Conormal

namespace Differentials

/-- The map on degree `0` differential terms induced by a morphism of presentations. -/
@[stacks 08TY "differential term map"]
noncomputable def map
    (f : Hom phi alpha phi' alpha') :
    (extendAlong f.target).obj (conormalTensorTerm phi alpha) ⟶
      conormalTensorTerm phi' alpha' :=
  extend f (RelativeDifferentials.map f.baseSq)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The adjunct of the tensor-differential map sends the scalar-extended `d x`
to the scalar-extended differential of the image of `x` in the presenting algebra. -/
theorem map_adj_unit_d
    (f : Hom phi alpha phi' alpha') (U : Cᵒᵖ) (x : P.obj.obj U) :
    (((extendRestrictAdj f.target).homEquiv _ _ (map f)).val.app U)
      (((extendRestrictAdj alpha).unit.app (relativeDifferentials phi)).val.app U
        (((relativeDifferential phi).app U).d x)) =
      ((extendRestrictAdj alpha').unit.app (relativeDifferentials phi')).val.app U
        (((relativeDifferential phi').app U).d (f.middle.hom.app U x)) := by
  dsimp only [map, extend]
  rw [Equiv.apply_symm_apply]
  have h := ((extendRestrictAdj alpha).homEquiv _ _).apply_symm_apply
    (RelativeDifferentials.map f.baseSq ≫
      (restrictionAlong f.middle).map
        ((extendRestrictAdj alpha').unit.app (relativeDifferentials phi')) ≫
      (restrictionIso f).hom.app (conormalTensorTerm phi' alpha'))
  have hd := congrArg (fun k ↦
    k.val.app U (((relativeDifferential phi).app U).d x)) h
  change _ =
    ((extendRestrictAdj alpha').unit.app (relativeDifferentials phi')).val.app U
      ((RelativeDifferentials.map f.baseSq).val.app U
        (((relativeDifferential phi).app U).d x)) at hd
  rw [RelativeDifferentials.map_d] at hd
  exact hd

end Differentials

/-- The component function underlying the map of presentationwise naive cotangent complexes. -/
noncomputable def component
    (f : Hom phi alpha phi' alpha') (n : ℤ) :
    (extendAlong f.target).obj (term phi alpha n) ⟶ term phi' alpha' n :=
  match n with
  | Int.negSucc 0 => Conormal.map f
  | Int.ofNat 0 => Differentials.map f
  | _ => 0

/-- The component maps commute with the differentials of the presentationwise naive cotangent
complexes. -/
theorem component_comm
    (f : Hom phi alpha phi' alpha') (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    component f i ≫ (complex phi' alpha').d i j =
      ((extendComplex f.target).obj (complex phi alpha)).d i j ≫
        component f j := sorry

/-- The cochain map induced by a morphism of presentations. -/
@[stacks 08TY "map of presentationwise naive cotangent complexes"]
noncomputable def map
    (f : Hom phi alpha phi' alpha') :
    (extendComplex f.target).obj (complex phi alpha) ⟶ complex phi' alpha' where
  f n := component f n
  comm' i j hij := component_comm f i j hij

/-- The degree `-1` component of the presentation map is the conormal-term map. -/
theorem map_f_negOne (f : Hom phi alpha phi' alpha') :
    (map f).f (-1) = Conormal.map f := rfl

/-- The degree `0` component of the presentation map is the tensor-differential map. -/
theorem map_f_zero (f : Hom phi alpha phi' alpha') :
    (map f).f 0 = Differentials.map f := rfl

/-- The cochain map induced by the identity morphism of a presentation is the canonical
identity-extension comparison. -/
theorem map_id (phi : A ⟶ P) (alpha : P ⟶ B) :
    map (id phi alpha) =
      (extendComplexIdIso B).hom.app (complex phi alpha) := sorry

/-- Cochain maps induced by morphisms of presentations respect composition, with the canonical
comparison between successive extension of scalars and extension along the composite. -/
theorem map_comp
    {A'' P'' B'' : Sheaf J CommRingCat.{w}}
    {phi'' : A'' ⟶ P''} {alpha'' : P'' ⟶ B''}
    (f : Hom phi alpha phi' alpha')
    (g : Hom phi' alpha' phi'' alpha'') :
    map (comp f g) =
      (extendComplexCompIso f.target g.target).inv.app
          (complex phi alpha) ≫
        (extendComplex g.target).map (map f) ≫ map g := sorry

end Hom

end SheafOfModules.RingedSite.NaiveCotangent.Presentation

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation.Hom.Differentials

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable {A P Q B : Sheaf J CommRingCat.{w}}
variable {φ : A ⟶ P} {α : P ⟶ B} {β : A ⟶ Q} {γ : Q ⟶ B}
variable (m : P ⟶ Q) (hb : CommSq (𝟙 A) φ β m) (ht : CommSq m α γ (𝟙 B))

private theorem identity_adj (M : SheafOfModules (ringSheaf J B)) :
    (extendRestrictAdj (𝟙 B)).homEquiv _ _ ((extendIdIso B).hom.app M) =
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
        (ringSheafMap_id B)).hom.app M := by
  dsimp only [extendIdIso]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change 𝟙 M ≫ _ = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem unit_d (U : Cᵒᵖ) (x : P.obj.obj U) :
    (((extendRestrictAdj (𝟙 B)).homEquiv _ _
      (map (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ))).val.app U)
      (((extendRestrictAdj α).unit.app (relativeDifferentials φ)).val.app U
        (((relativeDifferential φ).app U).d x)) =
      ((extendRestrictAdj γ).unit.app (relativeDifferentials β)).val.app U
        (((relativeDifferential β).app U).d (m.hom.app U x)) := by
  exact map_adj_unit_d
    (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ) U x

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem projection_d (ψ : A ⟶ B) (hφ : φ ≫ α = ψ) (hβ : β ≫ γ = ψ)
    (U : Cᵒᵖ) (x : P.obj.obj U) :
    (conormalToDifferentialsOfComposite β γ ψ hβ).val.app U
      ((((extendRestrictAdj (𝟙 B)).homEquiv _ _
        (map (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ))).val.app U)
        (((extendRestrictAdj α).unit.app (relativeDifferentials φ)).val.app U
          (((relativeDifferential φ).app U).d x))) =
      (conormalToDifferentialsOfComposite φ α ψ hφ).val.app U
        (((extendRestrictAdj α).unit.app (relativeDifferentials φ)).val.app U
          (((relativeDifferential φ).app U).d x)) := by
  have hc := (congrArg
    (fun y ↦ (conormalToDifferentialsOfComposite β γ ψ hβ).val.app U y)
    (unit_d m hb ht U x)).trans
      (conormalToDifferentialsOfComposite_unit_d β γ ψ hβ U (m.hom.app U x))
  have ha := conormalToDifferentialsOfComposite_unit_d φ α ψ hφ U x
  have htarget : γ.hom.app U (m.hom.app U x) = α.hom.app U x := by
    have h := congrArg (fun k ↦ k.hom.app U x) ht.w
    exact h
  have hd : ((relativeDifferential ψ).app U).d (γ.hom.app U (m.hom.app U x)) =
      ((relativeDifferential ψ).app U).d (α.hom.app U x) :=
    congrArg (((relativeDifferential ψ).app U).d) htarget
  exact hc.trans (hd.trans ha.symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A map of presentations with the same base and target respects the conormal projections,
after transporting the two composite ring maps to the specified common map `ψ`. -/
theorem map_comp_conormalToDifferentials (ψ : A ⟶ B) (hφ : φ ≫ α = ψ) (hβ : β ≫ γ = ψ) :
    (extendIdIso B).inv.app (conormalTensorTerm φ α) ≫
      map (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ) ≫
      conormalToDifferentials β γ ≫ eqToHom (congrArg relativeDifferentials hβ) =
    conormalToDifferentials φ α ≫ eqToHom (congrArg relativeDifferentials hφ) := by
  rw [← conormalToDifferentialsOfComposite_eq β γ ψ hβ,
    ← conormalToDifferentialsOfComposite_eq φ α ψ hφ]
  apply (cancel_epi ((extendIdIso B).hom.app _)).1
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  apply ((extendRestrictAdj (𝟙 B)).homEquiv _ _).injective
  simp only [Category.assoc, Adjunction.homEquiv_naturality_right, identity_adj]
  apply ((extendRestrictAdj α).homEquiv _ _).injective
  simp only [(extendRestrictAdj α).homEquiv_unit]
  apply relativeDifferential_postcomp_injective φ
  ext U x
  exact projection_d m hb ht ψ hφ hβ U x

/-- Identity extension on complexes acts by identity extension in each degree. -/
private theorem identityComplex_inv_f
    (K : CochainComplex (SheafOfModules (ringSheaf J B)) ℤ) (n : ℤ) :
    ((extendComplexIdIso B).inv.app K).f n = (extendIdIso B).inv.app (K.X n) := by
  simp [extendComplexIdIso]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The degree-zero map, including the identity-extension comparison on complexes, respects
the conormal projections to the common composite. -/
theorem complex_component_comp_conormalToDifferentials
    (ψ : A ⟶ B) (hφ : φ ≫ α = ψ) (hβ : β ≫ γ = ψ) :
    (((extendComplexIdIso B).inv.app (complex φ α)).f 0 ≫
      map (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ)) ≫
      conormalToDifferentials β γ ≫ eqToHom (congrArg relativeDifferentials hβ) =
    conormalToDifferentials φ α ≫ eqToHom (congrArg relativeDifferentials hφ) := by
  rw [identityComplex_inv_f]
  change ((extendIdIso B).inv.app (conormalTensorTerm φ α) ≫
    map (⟨𝟙 A, m, 𝟙 B, hb, ht⟩ : Hom φ α β γ)) ≫ _ = _
  simpa only [Category.assoc] using map_comp_conormalToDifferentials m hb ht ψ hφ hβ

end SheafOfModules.RingedSite.NaiveCotangent.Presentation.Hom.Differentials
