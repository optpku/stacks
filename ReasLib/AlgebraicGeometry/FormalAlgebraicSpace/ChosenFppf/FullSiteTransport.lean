module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Sheafification
public import ReasLib.CategoryTheory.Sites.TypeSheafification

/-!
# Universe transport on the full big fppf site

The site is literally `Over S`; the topology comparison used here is
`full_bigTopology`. This module is independent of both algebraic-space and
formal-algebraic-space predicates. Its only universe-changing data is the
canonical `ULift` of sections and maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace AlgebraicGeometry.ChosenBigFppfSite

/-- Universe lifting of fppf sheaves of sets on `Over S` to sheaves on the
slice over `S` of the full chosen fppf presentation; the underlying presheaf of
the image of `F` is `F ⋙ uliftFunctor`. -/
def fullUliftSheafFunctor (S : Scheme.{u}) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) ⥤
      Sheaf (full.bigTopology S) (Type (u + 1)) :=
  ObjectProperty.lift _
    (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1})
    (fun F ↦ by
      rw [full_bigTopology]
      exact (isSheaf_iff_isSheaf_of_type _ _).2
        (Presieve.isSheaf_comp_uliftFunctor _
          ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)))

/-- The underlying presheaf of the universe lift of a sheaf is its composite
with `uliftFunctor`. -/
@[simp]
theorem fullUliftSheafFunctor_obj_obj (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    ((fullUliftSheafFunctor S).obj F).obj = F.obj ⋙ uliftFunctor.{u + 1} := rfl

/-- On sections, the transported map is the canonical lift of the original map. -/
@[simp]
theorem fullUliftSheafFunctor_map_app (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G)
    (U : (Over S)ᵒᵖ) (x : ULift.{u + 1} (F.obj.obj U)) :
    ((fullUliftSheafFunctor S).map f).hom.app U x = ⟨f.hom.app U x.down⟩ := rfl

/-- The lift forgets to postcomposition with the canonical universe lift. -/
@[simp]
theorem fullUliftSheafFunctor_comp_sheafToPresheaf (S : Scheme.{u}) :
    fullUliftSheafFunctor S ⋙ sheafToPresheaf _ _ =
      sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1} := rfl

instance fullUliftSheafFunctor_faithful (S : Scheme.{u}) :
    (fullUliftSheafFunctor S).Faithful := by
  letI : (fullUliftSheafFunctor S ⋙ sheafToPresheaf _ _).Faithful := by
    rw [fullUliftSheafFunctor_comp_sheafToPresheaf]
    infer_instance
  exact Functor.Faithful.of_comp _ (sheafToPresheaf _ _)

instance fullUliftSheafFunctor_full (S : Scheme.{u}) :
    (fullUliftSheafFunctor S).Full := by
  letI : (fullUliftSheafFunctor S ⋙ sheafToPresheaf _ _).Full := by
    rw [fullUliftSheafFunctor_comp_sheafToPresheaf]
    infer_instance
  exact Functor.Full.of_comp_faithful _ (sheafToPresheaf _ _)

/-- The full-site lift preserves every limit of a small diagram, in particular pullbacks. -/
instance fullUliftSheafFunctor_preservesLimits (S : Scheme.{u}) :
    PreservesLimitsOfSize.{v, u} (fullUliftSheafFunctor S) := by
  letI : PreservesLimitsOfSize.{v, u}
      (fullUliftSheafFunctor S ⋙ sheafToPresheaf _ _) := by
    rw [fullUliftSheafFunctor_comp_sheafToPresheaf]
    infer_instance
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

instance fullUliftSheafFunctor_preservesFiniteLimits (S : Scheme.{u}) :
    PreservesFiniteLimits (fullUliftSheafFunctor S) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, u} (fullUliftSheafFunctor S)

/-- A square of small sheaves is a pullback iff its full-site lift is a pullback. -/
theorem fullUliftSheafFunctor_isPullback_iff (S : Scheme.{u})
    {P X Y Z : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback ((fullUliftSheafFunctor S).map fst) ((fullUliftSheafFunctor S).map snd)
      ((fullUliftSheafFunctor S).map f) ((fullUliftSheafFunctor S).map g) ↔
      IsPullback fst snd f g := by
  constructor
  · intro h
    exact h.of_map_of_faithful (fullUliftSheafFunctor S)
  · intro h
    exact h.map (fullUliftSheafFunctor S)

/-- ULift does not change the sieve where a section lies in the image. -/
theorem fullUliftSheafFunctor_imageSieve (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G)
    {U : Over S} (x : G.obj.obj (op U)) :
    Presheaf.imageSieve ((fullUliftSheafFunctor S).map f).hom (ULift.up.{u + 1, u} x) =
      Presheaf.imageSieve f.hom x := by
  ext V a
  change (∃ t : ULift.{u + 1} (F.obj.obj (op V)),
    ULift.up.{u + 1, u} (f.hom.app _ t.down) = ULift.up.{u + 1, u} (G.obj.map a.op x)) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.down, congrArg ULift.down ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨ULift.up.{u + 1, u} t, congrArg ULift.up.{u + 1, u} ht⟩

/-- ULift does not change the sieve where two sections agree. -/
theorem fullUliftSheafFunctor_equalizerSieve (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u))
    {U : (Over S)ᵒᵖ} (x y : F.obj.obj U) :
    Presheaf.equalizerSieve (F := ((fullUliftSheafFunctor S).obj F).obj)
        (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) = Presheaf.equalizerSieve (F := F.obj) x y := by
  ext V a
  exact ULift.ext_iff

/-- Local surjectivity is preserved and reflected, with the actual full-site topology. -/
theorem fullUliftSheafFunctor_isLocallySurjective_iff (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    Sheaf.IsLocallySurjective ((fullUliftSheafFunctor S).map f) ↔
      Sheaf.IsLocallySurjective f := by
  change Presheaf.IsLocallySurjective (full.bigTopology S) _ ↔
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) _
  constructor
  · intro h
    constructor
    intro U x
    have hx := h.imageSieve_mem (ULift.up.{u + 1, u} x)
    rwa [fullUliftSheafFunctor_imageSieve, full_bigTopology] at hx
  · intro h
    constructor
    intro U x
    rcases x with ⟨x⟩
    rw [fullUliftSheafFunctor_imageSieve, full_bigTopology]
    exact h.imageSieve_mem x

/-- Local injectivity is preserved and reflected, with the actual full-site topology. -/
theorem fullUliftSheafFunctor_isLocallyInjective_iff (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    Sheaf.IsLocallyInjective ((fullUliftSheafFunctor S).map f) ↔
      Sheaf.IsLocallyInjective f := by
  change Presheaf.IsLocallyInjective (full.bigTopology S) _ ↔
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) _
  constructor
  · intro h
    constructor
    intro U x y hxy
    have hx := h.equalizerSieve_mem (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) (congrArg ULift.up.{u + 1, u} hxy)
    rwa [fullUliftSheafFunctor_equalizerSieve, full_bigTopology] at hx
  · intro h
    constructor
    intro U x y hxy
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    rw [fullUliftSheafFunctor_equalizerSieve, full_bigTopology]
    exact h.equalizerSieve_mem x y (congrArg ULift.down hxy)

/-- The canonical mathlib Yoneda embedding into small fppf sheaves. -/
abbrev fullSmallYonedaSheaf (S : Scheme.{u}) :
    Over S ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  (Scheme.fppfTopology.over S).yoneda

/-- The canonical comparison with full-site sheafified representables, natural in the
represented scheme. Its forward map is the sheafification unit, not a chosen isomorphism. -/
def fullUliftSheafFunctor_representableIso (S : Scheme.{u}) :
    fullSmallYonedaSheaf S ⋙ fullUliftSheafFunctor S ≅
      (full.bigTopology S).sheafifiedRepresentableFunctor :=
  NatIso.ofComponents
    (fun U ↦ sheafificationIso ((fullUliftSheafFunctor S).obj
      ((fullSmallYonedaSheaf S).obj U)))
    (by
      intro U V f
      apply Sheaf.hom_ext
      exact toSheafify_naturality _ _)

/-- The representable comparison is computed by the canonical sheafification unit. -/
@[simp]
theorem fullUliftSheafFunctor_representableIso_hom (S : Scheme.{u}) (U : Over S) :
    ((fullUliftSheafFunctor_representableIso S).hom.app U).hom =
      toSheafify (full.bigTopology S) (yoneda.obj U ⋙ uliftFunctor.{u + 1}) := rfl

/-! The next certificates use the existing presented-cover double-plus model.
They do not assume that the (large) category of all covers is `u`-small. -/

open Scheme.FppfSheafification

/-- A small presented matching family can be amalgamated in a large sheaf.
The map is uniquely characterized by its restrictions to the covering pieces. -/
def fullMatchingAmalgamation {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (s : FppfMatching F T) :
    PUnit.{u + 2} ⟶ G.obj (op T) :=
  hG.amalgamateOfArrows (fun p : s.pieces ↦ s.arrow p) s.arrow_covering
    (fun p ↦ TypeCat.ofHom fun _ ↦ η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2)))
    (by
      intro W p q a b h
      ext x
      change G.map a.op (η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2))) =
        G.map b.op (η.app _ (ULift.up.{u + 1, u} (s.val q.1 q.2)))
      rw [← η.naturality_apply, ← η.naturality_apply]
      exact congrArg (fun t ↦ η.app (op W) (ULift.up.{u + 1, u} t))
        (s.compatible p.2 q.2 a b h))

@[reassoc (attr := simp)]
theorem fullMatchingAmalgamation_map {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (s : FppfMatching F T) (p : s.pieces) :
    fullMatchingAmalgamation η hG s ≫ G.map (s.arrow p).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2))) :=
  hG.amalgamateOfArrows_map _ _ _ _ p

/-- Refinement agreement suffices for equality of the large amalgamations. -/
theorem fullMatchingAmalgamation_agree {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} {s t : FppfMatching F T} (h : s.Agree t) :
    fullMatchingAmalgamation η hG s = fullMatchingAmalgamation η hG t := by
  obtain ⟨ι, U, A, hU, p, q, hp, hq, fp, fq, hflat, hfp, wp, wq, hcover, heq⟩ := h
  have hc : Sieve.ofArrows _ (fun i ↦ presentedOverHom T (hU i) (A i)) ∈
      (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨hcover, fun i ↦ ⟨hflat i, hfp i⟩⟩
  apply hG.hom_ext_ofArrows _ hc
  intro i
  have hs : fullMatchingAmalgamation η hG s ≫
      G.map (presentedOverHom T (hU i) (A i)).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
        η.app _ (ULift.up.{u + 1, u} (F.map (fp i).op (s.val (p i) (hp i))))) := by
    rw [← wp i, op_comp, G.map_comp, ← Category.assoc]
    erw [fullMatchingAmalgamation_map η hG s ⟨p i, hp i⟩]
    ext x
    exact (η.naturality_apply (fp i).op (ULift.up.{u + 1, u} (s.val (p i) (hp i)))).symm
  have ht : fullMatchingAmalgamation η hG t ≫
      G.map (presentedOverHom T (hU i) (A i)).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
        η.app _ (ULift.up.{u + 1, u} (F.map (fq i).op (t.val (q i) (hq i))))) := by
    rw [← wq i, op_comp, G.map_comp, ← Category.assoc]
    erw [fullMatchingAmalgamation_map η hG t ⟨q i, hq i⟩]
    ext x
    exact (η.naturality_apply (fq i).op (ULift.up.{u + 1, u} (t.val (q i) (hq i)))).symm
  rw [hs, ht, heq i]

/-- A global section is sent to its specified image under amalgamation. -/
@[simp]
theorem fullMatchingAmalgamation_ofSection {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (x : F.obj (op T)) :
    fullMatchingAmalgamation η hG (FppfMatching.ofSection x) =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ η.app _ (ULift.up.{u + 1, u} x)) := by
  apply hG.hom_ext_ofArrows _ (FppfMatching.ofSection x).arrow_covering
  intro p
  rw [fullMatchingAmalgamation_map]
  ext y
  exact η.naturality_apply _ (ULift.up.{u + 1, u} x)

/-- The explicit small plus unit is locally injective, proved by testing its
quotient classes in the ordinary large sheafification. -/
theorem fullToPlusTypeU_isLocallyInjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (toPlusTypeU F) := by
  let J := Scheme.fppfTopology.over S
  let P := F ⋙ uliftFunctor.{u + 1}
  let G := sheafify J P
  let η := toSheafify J P
  have hG : Presheaf.IsSheaf J G := ((presheafToSheaf J (Type (u + 1))).obj P).property
  constructor
  intro T x y hxy
  let lift : (plusTypeU F).obj T → (PUnit.{u + 2} ⟶ G.obj T) :=
    Quot.lift (fullMatchingAmalgamation η hG)
      (fun _ _ h ↦ fullMatchingAmalgamation_agree η hG h)
  have he := congrArg lift hxy
  change fullMatchingAmalgamation η hG (FppfMatching.ofSection x) =
    fullMatchingAmalgamation η hG (FppfMatching.ofSection y) at he
  rw [fullMatchingAmalgamation_ofSection, fullMatchingAmalgamation_ofSection] at he
  have he' := congrArg (fun f : PUnit.{u + 2} ⟶ G.obj T ↦ f PUnit.unit) he
  have hx := Presheaf.equalizerSieve_mem J η (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) he'
  have hs : Presheaf.equalizerSieve (F := P) (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) =
      Presheaf.equalizerSieve (F := F) x y := by
    ext V a
    exact ULift.ext_iff
  rwa [hs] at hx

/-- The small double-plus unit is locally injective. -/
theorem fullToSheafifyTypeU_isLocallyInjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (toSheafifyTypeU F) := by
  haveI := fullToPlusTypeU_isLocallyInjective F
  haveI := fullToPlusTypeU_isLocallyInjective (plusTypeU F)
  have he : toSheafifyTypeU F = toPlusTypeU F ≫ toPlusTypeU (plusTypeU F) :=
    (toPlusTypeU_natural (toPlusTypeU F)).symm
  rw [he]
  infer_instance

/-- Local injectivity for the abstract small sheafification unit follows from the
explicit double-plus unit by uniqueness of left adjoints. -/
theorem fullToSheafify_isLocallyInjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (toSheafify (Scheme.fppfTopology.over S) F) := by
  let adj := fppfSheafificationAdjunction (S := S)
  let adj' := sheafificationAdjunction (Scheme.fppfTopology.over S) (Type u)
  haveI := fullToSheafifyTypeU_isLocallyInjective F
  change Presheaf.IsLocallyInjective _ (adj'.unit.app F)
  rw [← adj.unit_leftAdjointUniq_hom_app adj' F]
  change Presheaf.IsLocallyInjective _
    (toSheafifyTypeU F ≫ (sheafToPresheaf _ _).map ((adj.leftAdjointUniq adj').hom.app F))
  infer_instance

/-- The actual small fppf sheafification has precisely the locally bijective
weak equivalences. Local surjectivity uses the existing universe-independent
unit certificate; local injectivity is established above. -/
theorem fullFppf_WEqualsLocallyBijective (S : Scheme.{u}) :
    (Scheme.fppfTopology.over S).WEqualsLocallyBijective (Type u) := by
  letI := fullToSheafify_isLocallyInjective (S := S)
  letI : ∀ P : (Over S)ᵒᵖ ⥤ Type u,
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
        (toSheafify (Scheme.fppfTopology.over S) P) :=
    GrothendieckTopology.toSheafify_isLocallySurjective_type (Scheme.fppfTopology.over S)
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' _ _

/-- Local surjectivity of small presheaf maps is unchanged by the universe lift. -/
theorem fullPresheaf_isLocallySurjective_ulift_iff {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (f : F ⟶ G) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight f uliftFunctor.{u + 1}) ↔
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f := by
  have hs {U : Over S} (x : G.obj (op U)) :
      Presheaf.imageSieve (Functor.whiskerRight f uliftFunctor.{u + 1})
        (ULift.up.{u + 1, u} x) = Presheaf.imageSieve f x := by
    ext V a
    change (∃ t : ULift.{u + 1} (F.obj (op V)),
      ULift.up.{u + 1, u} (f.app _ t.down) = ULift.up.{u + 1, u} (G.map a.op x)) ↔ _
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.down, congrArg ULift.down ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨ULift.up.{u + 1, u} t, congrArg ULift.up.{u + 1, u} ht⟩
  constructor
  · intro h
    constructor
    intro U x
    simpa only [hs] using h.imageSieve_mem (ULift.up.{u + 1, u} x)
  · intro h
    constructor
    intro U x
    rcases x with ⟨x⟩
    simpa only [hs] using h.imageSieve_mem x

/-- Local injectivity of small presheaf maps is unchanged by the universe lift. -/
theorem fullPresheaf_isLocallyInjective_ulift_iff {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (f : F ⟶ G) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight f uliftFunctor.{u + 1}) ↔
      Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) f := by
  have hs {U : (Over S)ᵒᵖ} (x y : F.obj U) :
      Presheaf.equalizerSieve (F := F ⋙ uliftFunctor.{u + 1})
        (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) =
        Presheaf.equalizerSieve (F := F) x y := by
    ext V a
    exact ULift.ext_iff
  constructor
  · intro h
    constructor
    intro U x y hxy
    simpa only [hs] using h.equalizerSieve_mem
      (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) (congrArg ULift.up.{u + 1, u} hxy)
  · intro h
    constructor
    intro U x y hxy
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    rw [hs]
    exact h.equalizerSieve_mem x y (congrArg ULift.down hxy)

/-- The universe lift preserves sheafification on the full fppf site. -/
instance fullFppf_ulift_preservesSheafification (S : Scheme.{u}) :
    (Scheme.fppfTopology.over S).PreservesSheafification uliftFunctor.{u + 1, u} := by
  let J := Scheme.fppfTopology.over S
  letI := fullFppf_WEqualsLocallyBijective S
  constructor
  intro F G f hf
  change J.W (Functor.whiskerRight f uliftFunctor.{u + 1})
  rw [J.W_iff_isLocallyBijective] at hf ⊢
  exact ⟨(fullPresheaf_isLocallyInjective_ulift_iff f).2 hf.1,
    (fullPresheaf_isLocallySurjective_ulift_iff f).2 hf.2⟩

/-- Small sheaf colimits commute with lifting the value universe. The proof uses
sheafified presheaf colimit cocones and the canonical sheafification comparison. -/
instance fullFppf_ulift_preservesColimits (S : Scheme.{u}) :
    PreservesColimitsOfSize.{v, u}
      (sheafCompose (Scheme.fppfTopology.over S) uliftFunctor.{u + 1, u}) where
  preservesColimitsOfShape {K} := {
    preservesColimit := fun {D} ↦ by
      let J := Scheme.fppfTopology.over S
      let L := sheafCompose J uliftFunctor.{u + 1, u}
      let W := (Functor.whiskeringRight (Over S)ᵒᵖ (Type u) (Type (u + 1))).obj
        uliftFunctor.{u + 1, u}
      let E := colimit.cocone (D ⋙ sheafToPresheaf J (Type u))
      let E' : Cocone ((D ⋙ L) ⋙ sheafToPresheaf J (Type (u + 1))) := W.mapCocone E
      have hE := colimit.isColimit (D ⋙ sheafToPresheaf J (Type u))
      have hE' : IsColimit E' := isColimitOfPreserves W hE
      let e : Sheaf.sheafifyCocone E' ≅ L.mapCocone (Sheaf.sheafifyCocone E) :=
        Cocone.ext
          ((sheafComposeNatIso J uliftFunctor.{u + 1, u}
            (sheafificationAdjunction J (Type u))
            (sheafificationAdjunction J (Type (u + 1)))).app E.pt)
          (by
            intro k
            apply Sheaf.hom_ext
            change ((Sheaf.sheafifyCocone E').ι.app k).hom ≫ _ =
              Functor.whiskerRight ((Sheaf.sheafifyCocone E).ι.app k).hom uliftFunctor.{u + 1}
            rw [Sheaf.sheafifyCocone_ι_app_val, Sheaf.sheafifyCocone_ι_app_val]
            change (Functor.whiskerRight (E.ι.app k) uliftFunctor.{u + 1} ≫
              toSheafify J (E.pt ⋙ uliftFunctor.{u + 1})) ≫ _ = _
            rw [Category.assoc]
            erw [sheafComposeNatTrans_fac]
            rfl)
      exact preservesColimit_of_preserves_colimit_cocone
        (Sheaf.isColimitSheafifyCocone E hE)
        ((Sheaf.isColimitSheafifyCocone E' hE').ofIsoColimit e) }

/-- The actual topology equality gives a coefficient-independent equivalence.
Both directions leave the underlying presheaf and every morphism unchanged. -/
def fullTopologySheafEquivalence (S : Scheme.{u}) (A : Type w) [Category.{v} A] :
    Sheaf (Scheme.fppfTopology.over S) A ≌ Sheaf (full.bigTopology S) A where
  functor := ObjectProperty.lift _ (sheafToPresheaf _ _) (fun F ↦ by
    rw [full_bigTopology]
    exact F.property)
  inverse := ObjectProperty.lift _ (sheafToPresheaf _ _) (fun F ↦ by
    rw [← full_bigTopology S]
    exact F.property)
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    apply Sheaf.hom_ext
    change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
    simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    apply Sheaf.hom_ext
    change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
    simp)
  functor_unitIso_comp := by
    intro X
    apply Sheaf.hom_ext
    change (𝟙 X.obj) ≫ 𝟙 _ = 𝟙 _
    simp

/-- The full-site lift transports colimits of `Type u`-small diagrams. -/
instance fullUliftSheafFunctor_preservesColimits (S : Scheme.{u}) :
    PreservesColimitsOfSize.{v, u} (fullUliftSheafFunctor S) := by
  change PreservesColimitsOfSize.{v, u}
    (sheafCompose (Scheme.fppfTopology.over S) uliftFunctor.{u + 1, u} ⋙
      (fullTopologySheafEquivalence S (Type (u + 1))).functor)
  infer_instance

/-- A specified small sheaf colimit cocone is transported without choosing a new diagram. -/
def fullUliftSheafFunctor_isColimit {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    {D : K ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((fullUliftSheafFunctor S).mapCocone c) :=
  isColimitOfPreserves (fullUliftSheafFunctor S) hc

/-- Representable presentations are preserved and reflected by the full-site lift.
The relation object is transported using the canonical pullback comparison. -/
theorem fullUliftSheafFunctor_exists_presentation_iff {S : Scheme.{u}}
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (∃ (U R : Over S)
      (π : (full.bigTopology S).sheafifiedRepresentable U ⟶
        (fullUliftSheafFunctor S).obj F)
      (σ : (full.bigTopology S).sheafifiedRepresentable R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (U R : Over S) (π : (fullSmallYonedaSheaf S).obj U ⟶ F)
      (σ : (fullSmallYonedaSheaf S).obj R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ := by
  let L := fullUliftSheafFunctor S
  let e := fullUliftSheafFunctor_representableIso S
  constructor
  · rintro ⟨U, R, π, σ, hπ, hσ⟩
    letI := hπ
    letI := hσ
    let p : (fullSmallYonedaSheaf S).obj U ⟶ F := L.preimage ((e.app U).hom ≫ π)
    have hp : L.map p = (e.app U).hom ≫ π := L.map_preimage _
    let b : L.obj (pullback p p) ≅ pullback π π :=
      PreservesPullback.iso L p p ≪≫
        HasLimit.isoOfNatIso (cospanIsoMk (Iso.refl _) (e.app U) (e.app U)
          (by simpa using hp) (by simpa using hp))
    let t : (fullSmallYonedaSheaf S).obj R ⟶ pullback p p :=
      L.preimage ((e.app R).hom ≫ σ ≫ b.inv)
    refine ⟨U, R, p, t, ?_, ?_⟩
    · apply (fullUliftSheafFunctor_isLocallySurjective_iff S p).1
      rw [hp]
      infer_instance
    · apply (fullUliftSheafFunctor_isLocallySurjective_iff S t).1
      change Sheaf.IsLocallySurjective (L.map (L.preimage _))
      rw [L.map_preimage]
      infer_instance
  · rintro ⟨U, R, π, σ, hπ, hσ⟩
    letI := (fullUliftSheafFunctor_isLocallySurjective_iff S π).2 hπ
    letI := (fullUliftSheafFunctor_isLocallySurjective_iff S σ).2 hσ
    let p := (e.app U).inv ≫ L.map π
    let b : L.obj (pullback π π) ≅ pullback p p :=
      PreservesPullback.iso L π π ≪≫
        HasLimit.isoOfNatIso (cospanIsoMk (Iso.refl _) (e.app U) (e.app U)
          (by simp [p]) (by simp [p]))
    exact ⟨U, R, p, (e.app R).inv ≫ L.map σ ≫ b.hom,
      inferInstance, inferInstance⟩

/-- A small sheaf presentation is exactly the corresponding presentation of
its underlying presheaf. The pullbacks are identified by their universal property. -/
theorem fullSmallYonedaSheaf_exists_presentation_iff {S : Scheme.{u}}
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (∃ (U R : Over S) (π : (fullSmallYonedaSheaf S).obj U ⟶ F)
      (σ : (fullSmallYonedaSheaf S).obj R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (U R : Over S) (π : yoneda.obj U ⟶ F.obj)
      (σ : yoneda.obj R ⟶ pullback π π),
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ := by
  let V := sheafToPresheaf (Scheme.fppfTopology.over S) (Type u)
  constructor
  · rintro ⟨U, R, π, σ, hπ, hσ⟩
    letI := hσ
    exact ⟨U, R, π.hom, σ.hom ≫ (PreservesPullback.iso V π π).hom,
      hπ, inferInstance⟩
  · rintro ⟨U, R, π, σ, hπ, hσ⟩
    letI := hσ
    let p : (fullSmallYonedaSheaf S).obj U ⟶ F := ⟨π⟩
    let t : (fullSmallYonedaSheaf S).obj R ⟶ pullback p p :=
      ⟨σ ≫ (PreservesPullback.iso V p p).inv⟩
    exact ⟨U, R, p, t, hπ, inferInstance⟩

end AlgebraicGeometry.ChosenBigFppfSite
