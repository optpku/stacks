module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Preadditive.HomCongr
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing data on a family of opens

An `OpenFamily` records local derived modules and coherent restriction isomorphisms.  A
`Realization` bundles the local identifications of one ambient object with their compatibility
law, while `Realizes` is the proposition that such data exists.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

open OpenSubspace.Restriction

/-- Situation 20.45.3: coherent derived-module gluing data indexed by a family of opens. -/
@[stacks 0D67 "derived gluing data on an open family"]
structure OpenFamily (X : RingedSpace.{u}) (𝓑 : Set (Opens X.carrier)) where
  /-- The local derived module attached to an open in the family. -/
  obj (U : Opens X.carrier) (hU : U ∈ 𝓑) : moduleDerivedOnOpen X U
  /-- Restriction from a larger family member to a smaller one. -/
  ρ (U V : Opens X.carrier) (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hVU : V ≤ U) :
    (derivedBetween X hVU).obj (obj U hU) ≅ obj V hV
  /-- Restriction isomorphisms compose along a chain of inclusions. -/
  ρ_comp (U V W : Opens X.carrier)
      (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hW : W ∈ 𝓑) (hWV : W ≤ V) (hVU : V ≤ U) :
    ((derivedBetweenCompIso X hWV hVU).app (obj U hU)) ≪≫
        ρ U W hU hW (hWV.trans hVU) =
      (derivedBetween X hWV).mapIso (ρ U V hU hV hVU) ≪≫
        ρ V W hV hW hWV

namespace OpenFamily

variable {X : RingedSpace.{u}} {𝓑 : Set (Opens X.carrier)}

/-- Negative self-Ext groups of every local object vanish. -/
@[stacks 0D67 "negative local self-Ext vanishing"]
abbrev NegativeSelfExtVanishing (G : OpenFamily X 𝓑) : Prop :=
  ∀ (U : Opens X.carrier) (hU : U ∈ 𝓑) (i : ℤ), i < 0 →
    IsZero (AddCommGrpCat.of (Ext⁽i⁾(G.obj U hU, G.obj U hU)))

/-- Basiswise restriction isomorphisms from an ambient derived module to the local objects. -/
@[stacks 0D67 "local identifications of an open-family realization"]
abbrev LocalIso (G : OpenFamily X 𝓑) (K : ModuleDerived X) :=
  ∀ (U : Opens X.carrier) (hU : U ∈ 𝓑),
    (moduleRestrictionToOpenDerived X U).obj K ≅ G.obj U hU

/-- The local identifications of an ambient object respect every prescribed restriction
isomorphism. -/
@[stacks 0D67 "compatibility of an open-family realization"]
def IsRealization (G : OpenFamily X 𝓑) (K : ModuleDerived X) (e : G.LocalIso K) : Prop :=
  ∀ (U V : Opens X.carrier) (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hVU : V ≤ U),
    CommSq ((derivedCompIso X hVU).app K).inv (e V hV).hom
      ((derivedBetween X hVU).map (e U hU).hom) (G.ρ U V hU hV hVU).inv

/-- A realization of open-family gluing data by one ambient derived module. -/
@[stacks 0D67 "realization of derived open-family gluing data"]
structure Realization (G : OpenFamily X 𝓑) (K : ModuleDerived X) where
  /-- The basiswise identifications with the local objects. -/
  iso : G.LocalIso K
  /-- The identifications commute with all restriction isomorphisms. -/
  compatible : G.IsRealization K iso

/-- An ambient object realizes the gluing data when compatible local identifications exist. -/
@[stacks 0D67 "existence of an open-family realization"]
abbrev Realizes (G : OpenFamily X 𝓑) (K : ModuleDerived X) : Prop :=
  Nonempty (G.Realization K)

/-- The gluing datum admits some ambient realization. -/
@[stacks 0D67 "existence of an ambient realization"]
abbrev HasRealization (G : OpenFamily X 𝓑) : Prop :=
  ∃ K : ModuleDerived X, G.Realizes K

/-- Source-facing existential form of the bundled realization predicate. -/
@[stacks 0D67 "existential characterization of realizations"]
theorem realizes_iff_exists (G : OpenFamily X 𝓑) (K : ModuleDerived X) :
    G.Realizes K ↔ ∃ e : G.LocalIso K, G.IsRealization K e := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.iso, R.compatible⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e, he⟩⟩

/-- One compatibility square of a raw realization family. -/
@[stacks 0D67 "open-family realization square"]
theorem IsRealization.commSq {G : OpenFamily X 𝓑} {K : ModuleDerived X}
    {e : G.LocalIso K} (h : G.IsRealization K e)
    (U V : Opens X.carrier) (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hVU : V ≤ U) :
    CommSq ((derivedCompIso X hVU).app K).inv (e V hV).hom
      ((derivedBetween X hVU).map (e U hU).hom) (G.ρ U V hU hV hVU).inv :=
  h U V hU hV hVU

/-- Equational form of one raw realization compatibility square. -/
@[stacks 0D67 "open-family realization equation"]
theorem IsRealization.w {G : OpenFamily X 𝓑} {K : ModuleDerived X}
    {e : G.LocalIso K} (h : G.IsRealization K e)
    (U V : Opens X.carrier) (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hVU : V ≤ U) :
    ((derivedCompIso X hVU).app K).inv ≫
        (derivedBetween X hVU).map (e U hU).hom =
      (e V hV).hom ≫ (G.ρ U V hU hV hVU).inv :=
  (h U V hU hV hVU).w

/-- The compatibility square carried by a bundled realization. -/
@[stacks 0D67 "bundled open-family realization square"]
theorem Realization.commSq {G : OpenFamily X 𝓑} {K : ModuleDerived X}
    (R : G.Realization K) (U V : Opens X.carrier)
    (hU : U ∈ 𝓑) (hV : V ∈ 𝓑) (hVU : V ≤ U) :
    CommSq ((derivedCompIso X hVU).app K).inv (R.iso V hV).hom
      ((derivedBetween X hVU).map (R.iso U hU).hom) (G.ρ U V hU hV hVU).inv :=
  R.compatible U V hU hV hVU

/-- An isomorphism of ambient objects is compatible with two realizations when its restrictions
intertwine all their local identifications. -/
@[stacks 0D67 "compatible isomorphism between open-family realizations"]
abbrev IsCompatibleIso {G : OpenFamily X 𝓑} {K L : ModuleDerived X}
    (R : G.Realization K) (S : G.Realization L) (e : K ≅ L) : Prop :=
  ∀ (U : Opens X.carrier) (hU : U ∈ 𝓑),
    CommSq ((moduleRestrictionToOpenDerived X U).map e.hom)
      (R.iso U hU).hom (S.iso U hU).hom (𝟙 (G.obj U hU))

/-- One local square of a compatible isomorphism between realizations. -/
@[stacks 0D67 "local square of a compatible realization isomorphism"]
theorem IsCompatibleIso.commSq {G : OpenFamily X 𝓑} {K L : ModuleDerived X}
    {R : G.Realization K} {S : G.Realization L} {e : K ≅ L}
    (h : IsCompatibleIso R S e) (U : Opens X.carrier) (hU : U ∈ 𝓑) :
    CommSq ((moduleRestrictionToOpenDerived X U).map e.hom)
      (R.iso U hU).hom (S.iso U hU).hom (𝟙 (G.obj U hU)) := h U hU

/-- Equational form of compatibility of an isomorphism between realizations. -/
@[stacks 0D67 "equation for a compatible realization isomorphism"]
theorem IsCompatibleIso.w {G : OpenFamily X 𝓑} {K L : ModuleDerived X}
    {R : G.Realization K} {S : G.Realization L} {e : K ≅ L}
    (h : IsCompatibleIso R S e) (U : Opens X.carrier) (hU : U ∈ 𝓑) :
    (moduleRestrictionToOpenDerived X U).map e.hom ≫ (S.iso U hU).hom =
      (R.iso U hU).hom := by
  simpa using (h U hU).w

end OpenFamily

namespace HomDescent

set_option backward.isDefEq.respectTransparency false

variable {X : RingedSpace.{u}} {ι : Type u}

open ModuleDerived.InternalHom
open ModuleDerived.Pushforward.Cohomology

/-- Restriction of local derived morphisms along an inclusion of opens, transported
by the specified restriction-composition comparison. -/
def localHomRestriction (K L : ModuleDerived X) {V W : Opens X.carrier}
    (h : W ≤ V)
    (f : (moduleRestrictionToOpenDerived X V).obj K ⟶
      (moduleRestrictionToOpenDerived X V).obj L) :
    (moduleRestrictionToOpenDerived X W).obj K ⟶
      (moduleRestrictionToOpenDerived X W).obj L :=
  ((derivedCompIso X h).app K).inv ≫ (derivedBetween X h).map f ≫
    ((derivedCompIso X h).app L).hom

/-- Restriction along the identity inclusion is the identity on local Hom. -/
@[simp]
theorem localHomRestriction_refl (K L : ModuleDerived X) (V : Opens X.carrier)
    (f : (moduleRestrictionToOpenDerived X V).obj K ⟶
      (moduleRestrictionToOpenDerived X V).obj L) :
    localHomRestriction K L (le_refl V) f = f := by
  simp only [localHomRestriction, derivedCompIso_right_unit]
  simpa [Category.assoc] using (derivedBetweenIdIso X V).hom.naturality f
    |> congrArg (fun t => ((derivedBetweenIdIso X V).app
      ((moduleRestrictionToOpenDerived X V).obj K)).inv ≫ t)

/-- Restriction along nested inclusions composes. This is the open-variable law,
rather than preservation of composition of two morphisms on one open. -/
theorem localHomRestriction_trans (K L : ModuleDerived X)
    {T W V : Opens X.carrier} (hTW : T ≤ W) (hWV : W ≤ V)
    (f : (moduleRestrictionToOpenDerived X V).obj K ⟶
      (moduleRestrictionToOpenDerived X V).obj L) :
    localHomRestriction K L hTW (localHomRestriction K L hWV f) =
      localHomRestriction K L (hTW.trans hWV) f := by
  have hc (M : ModuleDerived X) := congrArg (fun e => e.app M)
    (derivedCompIso_associativity X hTW hWV)
  have hh (M : ModuleDerived X) := congrArg Iso.hom (hc M)
  have hi (M : ModuleDerived X) := congrArg Iso.inv (hc M)
  simp only [Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.comp_id, Category.id_comp] at hh hi
  simp only [localHomRestriction, Functor.map_comp, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [← Category.assoc, ← Category.assoc, hi K]
  simp only [Category.assoc]
  rw [hh L]
  rw [reassoc_of% (derivedBetweenCompIso X hTW hWV).hom.naturality f]
  simp

/-- The actual local-Hom presheaf, with maps fixed by derived restriction. -/
def localHomPresheaf (K L : ModuleDerived X) :
    (Opens X.carrier)ᵒᵖ ⥤ Type (u + 1) where
  obj V := (moduleRestrictionToOpenDerived X V.unop).obj K ⟶
    (moduleRestrictionToOpenDerived X V.unop).obj L
  map i := ↾fun f => localHomRestriction K L (leOfHom i.unop) f
  map_id V := by ext f; exact localHomRestriction_refl K L V.unop f
  map_comp i j := by
    ext f
    exact (localHomRestriction_trans K L (leOfHom j.unop) (leOfHom i.unop) f).symm

/-- The RHom comparison is natural for the restriction maps of the actual
local-Hom presheaf. -/
theorem actualOpenH0ToHom_localHomRestriction
    (K L : ModuleDerived X) {W U : Opens X.carrier} (h : W ≤ U)
    (a : moduleOpenHypercohomology X U ((targetFunctor X K).obj L) 0) :
    actualOpenH0ToHom X W K L
        ((nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj L) 0).map
          (homOfLE h).op a) =
      localHomRestriction K L h (actualOpenH0ToHom X U K L a) := by
  exact actualOpenH0ToHom_restriction X h K L a

/-- The underlying type-valued presheaf of native degree-zero open hypercohomology,
with the `ULift` already present in the specified comparison isomorphisms. -/
def actualOpenH0NativePresheaf (K L : ModuleDerived X) :
    (Opens X.carrier)ᵒᵖ ⥤ Type (u + 1) :=
  nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj L) 0 ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ forget AddCommGrpCat.{u + 1}

set_option backward.isDefEq.respectTransparency false in
/-- The actual open RHom comparison is an isomorphism of presheaves. Its
components are exactly `actualOpenH0Iso`; naturality is the restriction
formula proved from the common model comparison. -/
def actualOpenH0PresheafIso (K L : ModuleDerived X) :
    actualOpenH0NativePresheaf K L ≅ localHomPresheaf K L := by
  refine NatIso.ofComponents (fun U ↦
    (forget AddCommGrpCat.{u + 1}).mapIso
      (actualOpenH0Iso X U.unop K L)) ?_
  intro U V f
  let h := leOfHom f.unop
  have hf : f = (homOfLE h).op := Subsingleton.elim _ _
  rw [hf]
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  change
    (actualOpenH0Iso X V.unop K L).hom (ULift.up
      ((nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj L) 0).map
        (homOfLE h).op a)) =
      localHomRestriction K L h
        ((actualOpenH0Iso X U.unop K L).hom (ULift.up a))
  rw [actualOpenH0Iso_hom_apply, actualOpenH0Iso_hom_apply]
  exact actualOpenH0ToHom_localHomRestriction K L h a

/-- Component calculation for the presheaf comparison on the chosen native
hypercohomology representative. -/
@[simp]
theorem actualOpenH0PresheafIso_hom_app_up (K L : ModuleDerived X)
    (U : Opens X.carrier)
    (a : moduleOpenHypercohomology X U ((targetFunctor X K).obj L) 0) :
    ((actualOpenH0PresheafIso K L).hom.app (op U)) (ULift.up a) =
      actualOpenH0ToHom X U K L a := by
  rfl

/-- Top-open normalization uses the specified derived restriction functor. -/
theorem localHom_top_bijective (K L : ModuleDerived X) :
    Function.Bijective ((moduleRestrictionToOpenDerived X ⊤).map (X := K) (Y := L)) :=
  (derivedTopHomAddEquiv X K L).bijective

/-- Local morphisms between two fixed global objects, with their actual overlap equations.
The overlap comparison uses only the existing restriction-composition isomorphisms;
it needs no Mayer–Vietoris or derived base-change construction.
This subtype contains no chosen global extension. -/
def CompatibleHom (U : ι → Opens X.carrier) (K L : ModuleDerived X) :=
  { s : ∀ i, (moduleRestrictionToOpenDerived X (U i)).obj K ⟶
      (moduleRestrictionToOpenDerived X (U i)).obj L //
    ∀ i j,
      (derivedBetween X (inf_le_left : U i ⊓ U j ≤ U i)).map (s i) ≫
          ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app L ≪≫
            ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app L).symm).hom =
        ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app K ≪≫
            ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app K).symm).hom ≫
          (derivedBetween X (inf_le_right : U i ⊓ U j ≤ U j)).map (s j) }

/-- Restriction of one global morphism to the cover. The map, including its overlap
equations, is fixed before any invertibility theorem is used. -/
def restriction (U : ι → Opens X.carrier) (K L : ModuleDerived X) :
    (K ⟶ L) ⟶ CompatibleHom U K L :=
  ↾fun f ↦ ⟨fun i ↦ (moduleRestrictionToOpenDerived X (U i)).map f, by
    intro i j
    exact ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i) ≪≫
      (derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).symm).hom.naturality f)⟩

/-- The overlap equation in `CompatibleHom` is exactly compatibility in the
actual local-Hom presheaf. -/
theorem compatibleHom_isCompatible (U : ι → Opens X.carrier) (K L : ModuleDerived X)
    (s : CompatibleHom U K L) :
    TopCat.Presheaf.IsCompatible (localHomPresheaf K L) U s.val := by
  intro i j
  change localHomRestriction K L inf_le_left (s.val i) =
    localHomRestriction K L inf_le_right (s.val j)
  have h := s.property i j
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  apply (cancel_mono ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app L).inv).1
  apply (cancel_epi ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app K).hom).1
  simp only [localHomRestriction, Iso.app_hom, Iso.app_inv, Category.assoc,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc] at h ⊢
  erw [Category.comp_id]
  exact h

/-- Restricting a global morphism first to the top open gives the original
restriction map to every smaller open. -/
@[simp]
theorem localHomRestriction_global (K L : ModuleDerived X)
    {V W : Opens X.carrier} (h : W ≤ V) (f : K ⟶ L) :
    localHomRestriction K L h ((moduleRestrictionToOpenDerived X V).map f) =
      (moduleRestrictionToOpenDerived X W).map f := by
  simpa [localHomRestriction, Category.assoc] using
    congrArg (fun t => ((derivedCompIso X h).app K).inv ≫ t)
      ((derivedCompIso X h).hom.naturality f)

/-- Sheafness of the actual local-Hom presheaf implies bijectivity of the original
restriction map. Top normalization and the overlap transport are explicit. -/
theorem restriction_bijective_of_isSheaf (U : ι → Opens X.carrier)
    (hU : iSup U = ⊤) (K L : ModuleDerived X)
    (hS : TopCat.Presheaf.IsSheaf (X := X.carrier) (localHomPresheaf K L)) :
    Function.Bijective (restriction U K L) := by
  let S : TopCat.Sheaf (Type (u + 1)) X.carrier := ⟨localHomPresheaf K L, hS⟩
  have gl (s : CompatibleHom U K L) := S.existsUnique_gluing' U ⊤
    (fun i => homOfLE le_top) (by rw [hU]) s.val (compatibleHom_isCompatible U K L s)
  constructor
  · intro f g hfg
    have hf (i : ι) : (moduleRestrictionToOpenDerived X (U i)).map f =
        (moduleRestrictionToOpenDerived X (U i)).map g :=
      congrArg (fun s : CompatibleHom U K L => s.val i) hfg
    apply (localHom_top_bijective K L).1
    obtain ⟨a, ha, hu⟩ := gl (restriction U K L g)
    have hrestr (t : K ⟶ L) (ht : ∀ i,
        (moduleRestrictionToOpenDerived X (U i)).map t =
          (moduleRestrictionToOpenDerived X (U i)).map g) :
        ∀ i, (localHomPresheaf K L).map (homOfLE (le_top : U i ≤ ⊤)).op
          ((moduleRestrictionToOpenDerived X ⊤).map t) =
            (restriction U K L g).val i := by
      intro i
      exact (localHomRestriction_global K L le_top t).trans (ht i)
    exact (hu _ (hrestr f hf)).trans (hu _ (hrestr g (fun _ => rfl))).symm
  · intro s
    obtain ⟨a, ha, _⟩ := gl s
    obtain ⟨f, hf⟩ := (localHom_top_bijective K L).2 a
    refine ⟨f, Subtype.ext (funext fun i => ?_)⟩
    have hi := ha i
    change localHomRestriction K L le_top a = s.val i at hi
    rw [← hf, localHomRestriction_global] at hi
    exact hi

/-- Invertibility of the specified restriction follows from the actual presheaf
sheaf condition; no inverse is selected to prove this condition. -/
theorem restriction_isIso_of_isSheaf (U : ι → Opens X.carrier)
    (hU : iSup U = ⊤) (K L : ModuleDerived X)
    (hS : TopCat.Presheaf.IsSheaf (X := X.carrier) (localHomPresheaf K L)) :
    IsIso (restriction U K L) :=
  (CategoryTheory.isIso_iff_bijective _).mpr (restriction_bijective_of_isSheaf U hU K L hS)

/-- Negative local Ext vanishes on all subopens of members of the cover. By Stacks 0D66
this is the hypothesis making local Hom a sheaf; it is not an existence assumption for
a global morphism. -/
def NegativeExt (U : ι → Opens X.carrier) (K L : ModuleDerived X) : Prop :=
  ∀ i (W : Opens X.carrier), W ≤ U i → ∀ n : ℤ, n < 0 →
    IsZero (AddCommGrpCat.of
      (Ext⁽n⁾((moduleRestrictionToOpenDerived X W).obj K,
        (moduleRestrictionToOpenDerived X W).obj L)))

/-- The canonical restriction map is invertible when local Hom is a sheaf. Its inverse
is the unique amalgamation operation, not an arbitrary choice of an isomorphism of
derived objects. This named proof is the sole inverse obligation for Hom descent. -/
theorem restriction_isIso (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    (K L : ModuleDerived X) (hneg : NegativeExt U K L) :
    IsIso (restriction U K L) := sorry

/-- Descend prescribed compatible local morphisms by inverting the fixed restriction map.
Only the unique inverse of that map is used. -/
noncomputable def hom (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    (K L : ModuleDerived X) (hneg : NegativeExt U K L)
    (s : CompatibleHom U K L) : K ⟶ L :=
  (@asIso _ _ _ _ (restriction U K L) (restriction_isIso U hU K L hneg)).inv s

/-- The descended morphism restricts to every specified local morphism. -/
theorem hom_restrict (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    (K L : ModuleDerived X) (hneg : NegativeExt U K L)
    (s : CompatibleHom U K L) (i : ι) :
    (moduleRestrictionToOpenDerived X (U i)).map (hom U hU K L hneg s) = s.val i := by
  let e := @asIso _ _ _ _ (restriction U K L) (restriction_isIso U hU K L hneg)
  exact congrArg (fun t : CompatibleHom U K L ↦ t.val i) (e.toEquiv.apply_symm_apply s)

/-- Local Hom separation gives uniqueness among morphisms with the prescribed restrictions. -/
theorem hom_ext (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    (K L : ModuleDerived X) (hneg : NegativeExt U K L)
    (f g : K ⟶ L)
    (h : ∀ i, (moduleRestrictionToOpenDerived X (U i)).map f =
      (moduleRestrictionToOpenDerived X (U i)).map g) : f = g := by
  let e := @asIso _ _ _ _ (restriction U K L) (restriction_isIso U hU K L hneg)
  apply e.toEquiv.injective
  exact Subtype.ext (funext h)

/-- Transport negative Ext along specified local isomorphisms, including on subopens. -/
theorem NegativeExt.of_localIso (U : ι → Opens X.carrier)
    {K L K' L' : ModuleDerived X} (hneg : NegativeExt U K L)
    (eK : ∀ i, (moduleRestrictionToOpenDerived X (U i)).obj K' ≅
      (moduleRestrictionToOpenDerived X (U i)).obj K)
    (eL : ∀ i, (moduleRestrictionToOpenDerived X (U i)).obj L' ≅
      (moduleRestrictionToOpenDerived X (U i)).obj L) : NegativeExt U K' L' := by
  intro i W hW n hn
  let R := derivedBetween X hW
  let k : (moduleRestrictionToOpenDerived X W).obj K' ≅
      (moduleRestrictionToOpenDerived X W).obj K :=
    ((derivedCompIso X hW).app K').symm ≪≫ R.mapIso (eK i) ≪≫
      (derivedCompIso X hW).app K
  let l : (moduleRestrictionToOpenDerived X W).obj L' ≅
      (moduleRestrictionToOpenDerived X W).obj L :=
    ((derivedCompIso X hW).app L').symm ≪≫ R.mapIso (eL i) ≪≫
      (derivedCompIso X hW).app L
  exact IsZero.of_iso (hneg i W hW n hn)
    (Iso.homCongrAddEquiv k ((shiftFunctor _ n).mapIso l)).toAddCommGrpIso

set_option backward.isDefEq.respectTransparency false in
/-- A morphism with specified invertible restrictions is invertible. The inverse is
obtained by descending the local inverses and the two laws follow from Hom separation. -/
theorem isIso_of_restrict_iso (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    {K L : ModuleDerived X} (hneg : NegativeExt U K L) (f : K ⟶ L)
    (e : ∀ i, (moduleRestrictionToOpenDerived X (U i)).obj K ≅
      (moduleRestrictionToOpenDerived X (U i)).obj L)
    (hf : ∀ i, (moduleRestrictionToOpenDerived X (U i)).map f = (e i).hom) :
    IsIso f := by
  have hinv : (fun i ↦ (e i).inv) ∈
      { s | ∀ i j,
        (derivedBetween X (inf_le_left : U i ⊓ U j ≤ U i)).map (s i) ≫
            ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app K ≪≫
              ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app K).symm).hom =
          ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app L ≪≫
              ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app L).symm).hom ≫
            (derivedBetween X (inf_le_right : U i ⊓ U j ≤ U j)).map (s j) } := by
    intro i j
    let Ri := derivedBetween X (inf_le_left : U i ⊓ U j ≤ U i)
    let Rj := derivedBetween X (inf_le_right : U i ⊓ U j ≤ U j)
    let tK := (derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app K ≪≫
      ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app K).symm
    let tL := (derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i)).app L ≪≫
      ((derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).app L).symm
    have h : Ri.mapIso (e i) ≪≫ tL = tK ≪≫ Rj.mapIso (e j) := by
      apply Iso.ext
      simpa [Ri, Rj, tK, tL, hf] using
        ((derivedCompIso X (inf_le_left : U i ⊓ U j ≤ U i) ≪≫
          (derivedCompIso X (inf_le_right : U i ⊓ U j ≤ U j)).symm).hom.naturality f)
    have h' := congrArg (fun q ↦ tL.hom ≫ q ≫ tK.hom) (congrArg Iso.inv h)
    simpa [Ri, Rj, tK, tL, Category.assoc] using h'
  let s : CompatibleHom U L K := ⟨fun i ↦ (e i).inv, hinv⟩
  have hLK : NegativeExt U L K := NegativeExt.of_localIso U hneg (fun i ↦ (e i).symm) e
  have hKK : NegativeExt U K K := NegativeExt.of_localIso U hneg (fun _ ↦ Iso.refl _) e
  have hLL : NegativeExt U L L := NegativeExt.of_localIso U hneg (fun i ↦ (e i).symm)
    (fun _ ↦ Iso.refl _)
  let g := hom U hU L K hLK s
  have hfg : f ≫ g = 𝟙 K := by
    apply hom_ext U hU K K hKK
    intro i
    rw [Functor.map_comp, hf i, hom_restrict]
    exact (e i).hom_inv_id.trans ((moduleRestrictionToOpenDerived X (U i)).map_id K).symm
  have hgf : g ≫ f = 𝟙 L := by
    apply hom_ext U hU L L hLL
    intro i
    rw [Functor.map_comp, hf i, hom_restrict]
    exact (e i).inv_hom_id.trans ((moduleRestrictionToOpenDerived X (U i)).map_id L).symm
  exact ⟨⟨g, hfg, hgf⟩⟩

end HomDescent

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

end
