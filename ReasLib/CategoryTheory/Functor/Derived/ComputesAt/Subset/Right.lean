module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Equivalence.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Right Derived Functors from a Good Subset

This leaf turns a denominator-cofinal object property on which a functor inverts the relevant
denominators into right-derived computation and source-definedness everywhere. The primary
conclusions retain essential constancy; the weaker Mathlib pointwise-existence consequence remains
available separately. Everything is stated for an arbitrary saturated multiplicative system,
independently of any derived-category presentation.  The full-subcategory API uses mathlib's
canonical right-resolution interface, so applications do not unpack denominator witnesses.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MorphismProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.IsSaturatedMultiplicativeSystem]

/-- Stacks 06XN: an object in a denominator-cofinal good subset computes the pointwise
right-derived value when `F` inverts denominators between good objects. -/
@[stacks 06XN]
theorem RightDerived.ComputesAt.of_mem_subset
    (I : ObjectProperty D)
    (hI_reaches : ∀ X : D, ∃ (X' : D) (s : X ⟶ X'), I X' ∧ S s)
    (hI_isIso :
      ∀ {X X' : D} (s : X ⟶ X'), I X → I X' → S s → IsIso (F.map s))
    {X : D} (hX : I X) :
    RightDerived.ComputesAt F S X := sorry

/-- Stacks 06XN: a denominator-cofinal object property on which the functor inverts internal
denominators makes the right-derived functor source-defined everywhere. -/
@[stacks 06XN]
theorem RightDerived.EverywhereDefined.of_subset
    (I : ObjectProperty D)
    (hI_reaches : ∀ X : D, ∃ (X' : D) (s : X ⟶ X'), I X' ∧ S s)
    (hI_isIso :
      ∀ {X X' : D} (s : X ⟶ X'), I X → I X' → S s → IsIso (F.map s)) :
    Functor.RightDerived.EverywhereDefined F S := sorry

/-- Stacks 06XN: a denominator-cofinal object property on which `F` inverts denominators
supplies pointwise right-derived values at every object. -/
@[stacks 06XN]
theorem RightDerived.EverywhereDefined.hasPointwise_of_subset
    (I : ObjectProperty D)
    (hI_reaches : ∀ X : D, ∃ (X' : D) (s : X ⟶ X'), I X' ∧ S s)
    (hI_isIso :
      ∀ {X X' : D} (s : X ⟶ X'), I X → I X' → S s → IsIso (F.map s)) :
    F.HasPointwiseRightDerivedFunctor S := by
  letI := RightDerived.EverywhereDefined.of_subset F S I hI_reaches hI_isIso
  infer_instance

/-- Stacks 06XN: a denominator-cofinal object property on which `F` inverts internal
denominators supplies a total right-derived functor. This is an ordinary theorem rather than a
proof-dependent instance, so callers install it only at a concrete derived construction. -/
@[stacks 06XN]
theorem RightDerived.EverywhereDefined.hasFunctor_of_subset
    (I : ObjectProperty D)
    (hI_reaches : ∀ X : D, ∃ (X' : D) (s : X ⟶ X'), I X' ∧ S s)
    (hI_isIso :
      ∀ {X X' : D} (s : X ⟶ X'), I X → I X' → S s → IsIso (F.map s)) :
    F.HasRightDerivedFunctor S := by
  letI := RightDerived.EverywhereDefined.hasPointwise_of_subset F S I hI_reaches hI_isIso
  infer_instance

/-- Stacks 06XN: an object in a full subcategory admitting right resolutions computes its
right-derived value when the restricted denominator system is inverted by `P.ι ⋙ F`. -/
@[stacks 06XN "right-derived computation from a full subcategory"]
theorem RightDerived.ComputesAt.of_fullSubcategory
    (P : ObjectProperty D)
    [(fullSubcategoryLocalizerMorphism P S).HasRightResolutions]
    (hF : (fullSubcategoryLocalizationSystem P S).IsInvertedBy (P.ι ⋙ F))
    {X : D} (hX : P X) :
    RightDerived.ComputesAt F S X := sorry

/-- Stacks 06XN: right resolutions by a full subcategory on which `P.ι ⋙ F` inverts the
restricted denominators make the right-derived functor source-defined everywhere. -/
@[stacks 06XN "right-derived source-definedness from a full subcategory"]
theorem RightDerived.EverywhereDefined.of_fullSubcategory
    (P : ObjectProperty D)
    [(fullSubcategoryLocalizerMorphism P S).HasRightResolutions]
    (hF : (fullSubcategoryLocalizationSystem P S).IsInvertedBy (P.ι ⋙ F)) :
    Functor.RightDerived.EverywhereDefined F S := sorry

/-- Stacks 06XN: right resolutions by a full subcategory on which the restricted functor
inverts denominators supply pointwise right-derived values at every object. -/
@[stacks 06XN "pointwise right-derived existence from a full subcategory"]
theorem RightDerived.EverywhereDefined.hasPointwise_of_fullSubcategory
    (P : ObjectProperty D)
    [(fullSubcategoryLocalizerMorphism P S).HasRightResolutions]
    (hF : (fullSubcategoryLocalizationSystem P S).IsInvertedBy (P.ι ⋙ F)) :
    F.HasPointwiseRightDerivedFunctor S := by
  letI := RightDerived.EverywhereDefined.of_fullSubcategory F S P hF
  infer_instance

/-- Stacks 06XN: right resolutions by a full subcategory on which the restricted functor
inverts denominators supply a total right-derived functor. -/
@[stacks 06XN "total right-derived functor from a full subcategory"]
theorem RightDerived.EverywhereDefined.hasFunctor_of_fullSubcategory
    (P : ObjectProperty D)
    [(fullSubcategoryLocalizerMorphism P S).HasRightResolutions]
    (hF : (fullSubcategoryLocalizationSystem P S).IsInvertedBy (P.ι ⋙ F)) :
    F.HasRightDerivedFunctor S := by
  letI := RightDerived.EverywhereDefined.hasPointwise_of_fullSubcategory F S P hF
  infer_instance


end CategoryTheory.Functor

namespace CategoryTheory.Functor.RightDerived

open CategoryTheory.Limits

section ObjectwiseReplacement

variable {C : Type u₁} {E : Type u₂} [Category.{v₁} C] [Category.{v₂} E]
  (G : C ⥤ E) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
  (P : ObjectProperty C) (R : C → C) (η : ∀ X, X ⟶ R X)
  (hη : ∀ X, W (η X)) (hR : ∀ X, P (R X))
  (hG : ∀ {X Y} (s : X ⟶ Y), P X → P Y → W s → IsIso (G.map s))

namespace ObjectwiseReplacement

noncomputable section

/-- A fraction representing the specified localized arrow into the displayed replacement.
The existence theorem is mathlib's proved calculus-of-fractions theorem. -/
def roof (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) :
    W.LeftFraction j.left (R X) :=
  (Localization.exists_leftFraction W.Q W (j.hom ≫ W.Q.map (η X))).choose

def denominator (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) :
    R X ⟶ R (roof W R η X j).Y' :=
  (roof W R η X j).s ≫ η _

include hη in
theorem denominator_mem (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) :
    W (denominator W R η X j) :=
  W.comp_mem _ _ (roof W R η X j).hs (hη _)

/-- The chosen roof still represents the specified arrow after replacing its auxiliary object. -/
theorem roof_fac (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) :
    j.hom ≫ W.Q.map (η X) ≫ W.Q.map (denominator W R η X j) =
      W.Q.map ((roof W R η X j).f ≫ η _) := by
  let φ := roof W R η X j
  have hφ : j.hom ≫ W.Q.map (η X) =
      W.Q.map φ.f ≫ CategoryTheory.inv (W.Q.map φ.s) :=
    (Localization.exists_leftFraction W.Q W (j.hom ≫ W.Q.map (η X))).choose_spec
  rw [← Category.assoc, hφ]
  change (W.Q.map φ.f ≫ CategoryTheory.inv (W.Q.map φ.s)) ≫
    W.Q.map (φ.s ≫ η φ.Y') = W.Q.map (φ.f ≫ η φ.Y')
  simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]

include hη hR hG in
/-- Only the inverse of this specified denominator is used; no isomorphism is chosen. -/
theorem denominator_isIso (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) :
    IsIso (G.map (denominator W R η X j)) :=
  hG _ (hR X) (hR _) (denominator_mem W R η hη X j)

def leg (X : C) (j : CostructuredArrow W.Q (W.Q.obj X)) : G.obj j.left ⟶ G.obj (R X) :=
  letI := denominator_isIso G W P R η hη hR hG X j
  G.map ((roof W R η X j).f ≫ η _) ≫ CategoryTheory.inv (G.map (denominator W R η X j))

include hη hR hG in
/-- Equal localized fractions with a good target induce equal maps whenever their displayed
denominators are inverted. A common stage is replaced once more to make its denominator good. -/
theorem fraction_map_eq {Y Z : C} (hZ : P Z) (φ ψ : W.LeftFraction Y Z)
    [IsIso (G.map φ.s)] [IsIso (G.map ψ.s)]
    (h : φ.map W.Q (Localization.inverts W.Q W) =
      ψ.map W.Q (Localization.inverts W.Q W)) :
    G.map φ.f ≫ CategoryTheory.inv (G.map φ.s) =
      G.map ψ.f ≫ CategoryTheory.inv (G.map ψ.s) := by
  obtain ⟨T, t₁, t₂, hs, hf, ht⟩ :=
    (MorphismProperty.LeftFraction.map_eq_iff W.Q W φ ψ).mp h
  let d : Z ⟶ R T := (φ.s ≫ t₁) ≫ η T
  letI : IsIso (G.map d) :=
    hG d hZ (hR T) (W.comp_mem _ _ ht (hη T))
  have hd : d = (ψ.s ≫ t₂) ≫ η T := congrArg (fun a => a ≫ η T) hs
  apply (cancel_mono (G.map d)).1
  calc
    (G.map φ.f ≫ CategoryTheory.inv (G.map φ.s)) ≫ G.map d =
        G.map ((φ.f ≫ t₁) ≫ η T) := by
      simp only [d, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    _ = G.map ((ψ.f ≫ t₂) ≫ η T) := by rw [hf]
    _ = (G.map ψ.f ≫ CategoryTheory.inv (G.map ψ.s)) ≫ G.map d := by
      rw [hd]
      simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Any fraction representing the specified arrow computes the same explicit leg. -/
theorem leg_eq_of_fraction (X : C) (j : CostructuredArrow W.Q (W.Q.obj X))
    (φ : W.LeftFraction j.left (R X)) [IsIso (G.map φ.s)]
    (hφ : j.hom ≫ W.Q.map (η X) ≫ W.Q.map φ.s = W.Q.map φ.f) :
    leg G W P R η hη hR hG X j = G.map φ.f ≫ CategoryTheory.inv (G.map φ.s) := by
  let ψ : W.LeftFraction j.left (R X) :=
    ⟨(roof W R η X j).f ≫ η _, denominator W R η X j,
      denominator_mem W R η hη X j⟩
  letI : IsIso (G.map ψ.s) := denominator_isIso G W P R η hη hR hG X j
  letI : IsIso (W.Q.map ψ.s) := Localization.inverts W.Q W ψ.s ψ.hs
  have hψ : ψ.map W.Q (Localization.inverts W.Q W) = j.hom ≫ W.Q.map (η X) := by
    apply (cancel_mono (W.Q.map ψ.s)).1
    rw [MorphismProperty.LeftFraction.map_comp_map_s]
    simpa only [Category.assoc] using (roof_fac W R η X j).symm
  have hφ' : φ.map W.Q (Localization.inverts W.Q W) = j.hom ≫ W.Q.map (η X) := by
    apply (cancel_mono (W.Q.map φ.s)).1
    rw [MorphismProperty.LeftFraction.map_comp_map_s]
    simpa only [Category.assoc] using hφ.symm
  exact fraction_map_eq G W P R η hη hR hG (hR X) ψ φ (hψ.trans hφ'.symm)

/-- Fraction independence gives naturality of the explicit legs. -/
theorem leg_naturality (X : C) {j k : CostructuredArrow W.Q (W.Q.obj X)} (f : j ⟶ k) :
    G.map f.left ≫ leg G W P R η hη hR hG X k =
      leg G W P R η hη hR hG X j := by
  let φ : W.LeftFraction j.left (R X) :=
    ⟨f.left ≫ ((roof W R η X k).f ≫ η _), denominator W R η X k,
      denominator_mem W R η hη X k⟩
  letI : IsIso (G.map φ.s) := denominator_isIso G W P R η hη hR hG X k
  have hφ : j.hom ≫ W.Q.map (η X) ≫ W.Q.map φ.s = W.Q.map φ.f := by
    change j.hom ≫ W.Q.map (η X) ≫ W.Q.map (denominator W R η X k) =
      W.Q.map (f.left ≫ ((roof W R η X k).f ≫ η _))
    rw [Functor.map_comp, ← roof_fac W R η X k]
    simpa only [Category.assoc] using
      congrArg (fun a => a ≫ W.Q.map (η X) ≫ W.Q.map (denominator W R η X k))
        (CostructuredArrow.w f).symm
  calc
    G.map f.left ≫ leg G W P R η hη hR hG X k =
        G.map φ.f ≫ CategoryTheory.inv (G.map φ.s) := by
      simp only [leg, φ, Functor.map_comp, Category.assoc]
    _ = leg G W P R η hη hR hG X j :=
      (leg_eq_of_fraction G W P R η hη hR hG X j φ hφ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The leg at the actual replacement augmentation is the identity. -/
theorem leg_augmentation (X : C) :
    leg G W P R η hη hR hG X
      (CostructuredArrow.mk (Localization.isoOfHom W.Q W (η X) (hη X)).inv) =
        𝟙 (G.obj (R X)) := by
  let e := Localization.isoOfHom W.Q W (η X) (hη X)
  let i : CostructuredArrow W.Q (W.Q.obj X) := CostructuredArrow.mk e.inv
  let φ : W.LeftFraction (R X) (R X) := MorphismProperty.LeftFraction.ofHom W (𝟙 _)
  letI : IsIso (G.map φ.s) := by
    change IsIso (G.map (𝟙 (R X)))
    infer_instance
  have hφ : i.hom ≫ W.Q.map (η X) ≫ W.Q.map φ.s = W.Q.map φ.f := by
    change e.inv ≫ e.hom ≫ W.Q.map (𝟙 (R X)) = W.Q.map (𝟙 (R X))
    simp
  calc
    leg G W P R η hη hR hG X i =
        G.map (𝟙 (R X)) ≫ CategoryTheory.inv (G.map (𝟙 (R X))) :=
      leg_eq_of_fraction G W P R η hη hR hG X i φ hφ
    _ = 𝟙 (G.obj (R X)) := IsIso.hom_inv_id _

def cocone (X : C) : Cocone (CostructuredArrow.proj W.Q (W.Q.obj X) ⋙ G) where
  pt := G.obj (R X)
  ι := { app := leg G W P R η hη hR hG X
         naturality := fun _ _ f => by
           change G.map f.left ≫ _ = _ ≫ 𝟙 _
           rw [Category.comp_id]
           exact leg_naturality G W P R η hη hR hG X f }

/-- Descent is the competing cocone's leg at the actual replacement augmentation. -/
def desc (X : C) (s : Cocone (CostructuredArrow.proj W.Q (W.Q.obj X) ⋙ G)) :
    G.obj (R X) ⟶ s.pt :=
  s.ι.app (CostructuredArrow.mk (Localization.isoOfHom W.Q W (η X) (hη X)).inv)

set_option backward.isDefEq.respectTransparency false in
theorem desc_fac (X : C)
    (s : Cocone (CostructuredArrow.proj W.Q (W.Q.obj X) ⋙ G))
    (j : CostructuredArrow W.Q (W.Q.obj X)) :
    (cocone G W P R η hη hR hG X).ι.app j ≫ desc G W R η hη X s =
      s.ι.app j := by
  let e₀ := Localization.isoOfHom W.Q W (η X) (hη X)
  let i : CostructuredArrow W.Q (W.Q.obj X) := CostructuredArrow.mk e₀.inv
  let d := denominator W R η X j
  let u := (roof W R η X j).f ≫ η _
  let e := Localization.isoOfHom W.Q W d (denominator_mem W R η hη X j)
  let k : CostructuredArrow W.Q (W.Q.obj X) := CostructuredArrow.mk (e.inv ≫ e₀.inv)
  let ik : i ⟶ k := CostructuredArrow.homMk d (by
    change e.hom ≫ (e.inv ≫ e₀.inv) = e₀.inv
    simp)
  let jk : j ⟶ k := CostructuredArrow.homMk u (by
    change W.Q.map u ≫ (e.inv ≫ e₀.inv) = j.hom
    apply (cancel_mono e₀.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (roof_fac W R η X j).symm)
  have hik : G.map d ≫ s.ι.app k = s.ι.app i := s.w ik
  have hjk : G.map u ≫ s.ι.app k = s.ι.app j := s.w jk
  letI : IsIso (G.map d) := denominator_isIso G W P R η hη hR hG X j
  change (G.map u ≫ CategoryTheory.inv (G.map d)) ≫ s.ι.app i = s.ι.app j
  rw [← hik]
  simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using hjk

set_option backward.isDefEq.respectTransparency false in
theorem desc_uniq (X : C)
    (s : Cocone (CostructuredArrow.proj W.Q (W.Q.obj X) ⋙ G))
    (m : G.obj (R X) ⟶ s.pt)
    (hm : ∀ j, (cocone G W P R η hη hR hG X).ι.app j ≫ m = s.ι.app j) :
    m = desc G W R η hη X s := by
  let i : CostructuredArrow W.Q (W.Q.obj X) :=
    CostructuredArrow.mk (Localization.isoOfHom W.Q W (η X) (hη X)).inv
  have hi : (leg G W P R η hη hR hG X i : G.obj (R X) ⟶ G.obj (R X)) = 𝟙 _ :=
    leg_augmentation G W P R η hη hR hG X
  calc
    m = 𝟙 (G.obj (R X)) ≫ m := (Category.id_comp m).symm
    _ = leg G W P R η hη hR hG X i ≫ m :=
      congrArg (fun a : G.obj (R X) ⟶ G.obj (R X) => a ≫ m) hi.symm
    _ = desc G W R η hη X s := hm i

/-- The universal property has an explicit descent field, rather than an existence-selected one. -/
def isColimit (X : C) : IsColimit (cocone G W P R η hη hR hG X) where
  desc := desc G W R η hη X
  fac := desc_fac G W P R η hη hR hG X
  uniq := desc_uniq G W P R η hη hR hG X

/-- The explicit fraction cocone has a specified split leg and specified common stages.
Its essential-constancy certificate introduces no further choice of a value. -/
theorem cocone_isEssentiallyConstant (X : C) :
    (cocone G W P R η hη hR hG X).IsEssentiallyConstant := by
  let c := cocone G W P R η hη hR hG X
  let e₀ := Localization.isoOfHom W.Q W (η X) (hη X)
  let i : CostructuredArrow W.Q (W.Q.obj X) := CostructuredArrow.mk e₀.inv
  have hi : c.ι.app i = 𝟙 (G.obj (R X)) := by
    change (isColimit G W P R η hη hR hG X).desc c = 𝟙 _
    exact (isColimit G W P R η hη hR hG X).desc_self
  refine ⟨i, { section_ := 𝟙 (G.obj (R X)), id := ?_ }, ?_⟩
  · change 𝟙 (G.obj (R X)) ≫ c.ι.app i = 𝟙 (G.obj (R X))
    rw [Category.id_comp, hi]
  intro j
  let φ := roof W R η X j
  let d := denominator W R η X j
  let u := φ.f ≫ η φ.Y'
  let e := Localization.isoOfHom W.Q W d (denominator_mem W R η hη X j)
  let k : CostructuredArrow W.Q (W.Q.obj X) := CostructuredArrow.mk (e.inv ≫ e₀.inv)
  let ik : i ⟶ k := CostructuredArrow.homMk d (by
    change e.hom ≫ (e.inv ≫ e₀.inv) = e₀.inv
    simp)
  have hφ : j.hom ≫ W.Q.map (η X) =
      W.Q.map φ.f ≫ CategoryTheory.inv (W.Q.map φ.s) :=
    (Localization.exists_leftFraction W.Q W (j.hom ≫ W.Q.map (η X))).choose_spec
  have hu : W.Q.map u ≫ e.inv = j.hom ≫ e₀.hom := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change W.Q.map u = j.hom ≫ W.Q.map (η X) ≫ W.Q.map d
    rw [← Category.assoc, hφ]
    dsimp only [u, d, denominator]
    rw [Functor.map_comp, Functor.map_comp]
    change W.Q.map φ.f ≫ W.Q.map (η φ.Y') =
      (W.Q.map φ.f ≫ CategoryTheory.inv (W.Q.map φ.s)) ≫
        W.Q.map φ.s ≫ W.Q.map (η φ.Y')
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  let jk : j ⟶ k := CostructuredArrow.homMk u (by
    change W.Q.map u ≫ (e.inv ≫ e₀.inv) = j.hom
    rw [← Category.assoc, hu]
    simp)
  refine ⟨k, ik, jk, ?_⟩
  change G.map u = leg G W P R η hη hR hG X j ≫ 𝟙 _ ≫ G.map d
  letI := denominator_isIso G W P R η hη hR hG X j
  change G.map u = (G.map u ≫ CategoryTheory.inv (G.map d)) ≫ 𝟙 _ ≫ G.map d
  simp only [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

include hη hR hG in
theorem hasPointwise : G.HasPointwiseRightDerivedFunctor W := fun X =>
  ⟨⟨⟨cocone G W P R η hη hR hG X, isColimit G W P R η hη hR hG X⟩⟩⟩

end

end ObjectwiseReplacement

end ObjectwiseReplacement

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  (J : D ⥤ D) (η : 𝟭 D ⟶ J)
  (hη : ∀ X, S (η.app X)) (hJF : S.IsInvertedBy (J ⋙ F))

noncomputable section

/-- The localization of the actual replacement functor, before asserting any Kan property. -/
def replacementLift : S.Localization ⥤ D' :=
  Localization.lift (J ⋙ F) hJF S.Q

/-- The unit is the image of the given augmentation, followed by the localization factorization. -/
def replacementUnit : F ⟶ S.Q ⋙ replacementLift F S J hJF :=
  whiskerRight η F ≫ (Localization.fac (J ⋙ F) hJF S.Q).inv

/-- A pointwise cocone whose vertex is the actual replacement value `F(J X)`. -/
def replacementCocone (X : D) : Cocone (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F) :=
  ((LeftExtension.mk _ (replacementUnit F S J η hJF)).coconeAt (S.Q.obj X)).extend
    ((Localization.fac (J ⋙ F) hJF S.Q).hom.app X)

/-- Descent evaluates the supplied cocone on the replacement and the inverse of the localized
augmentation. No existence theorem is used to select this map. -/
def replacementDesc (X : D)
    (s : Cocone (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F)) :
    F.obj (J.obj X) ⟶ s.pt :=
  s.ι.app (CostructuredArrow.mk (Localization.isoOfHom S.Q S (η.app X) (hη X)).inv)

/-- The explicit descent factors every leg of the replacement cocone. -/
theorem replacementDesc_fac
    (hηJ : ∀ X, IsIso (F.map (η.app (J.obj X)))) (X : D)
    (s : Cocone (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F))
    (j : CostructuredArrow S.Q (S.Q.obj X)) :
    (replacementCocone F S J η hJF X).ι.app j ≫
      replacementDesc F S J η hη X s = s.ι.app j := sorry

/-- The explicit descent is the unique map factoring all legs. -/
theorem replacementDesc_uniq
    (hηJ : ∀ X, IsIso (F.map (η.app (J.obj X)))) (X : D)
    (s : Cocone (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F))
    (m : F.obj (J.obj X) ⟶ s.pt)
    (hm : ∀ j, (replacementCocone F S J η hJF X).ι.app j ≫ m = s.ι.app j) :
    m = replacementDesc F S J η hη X s := sorry

/-- The pointwise Kan witness retains its explicit `desc` field. Only its laws are propositions. -/
def replacementIsColimit
    (hηJ : ∀ X, IsIso (F.map (η.app (J.obj X)))) (X : D) :
    IsColimit (replacementCocone F S J η hJF X) where
  desc := replacementDesc F S J η hη X
  fac := replacementDesc_fac F S J η hη hJF hηJ X
  uniq := replacementDesc_uniq F S J η hη hJF hηJ X

include hη hJF in
/-- A homotopical replacement with an invertible augmentation on replacement values supplies
pointwise right-derived values by the displayed cocones. -/
theorem hasPointwise_of_replacement
    (hηJ : ∀ X, IsIso (F.map (η.app (J.obj X)))) :
    F.HasPointwiseRightDerivedFunctor S := fun X =>
  ⟨⟨⟨replacementCocone F S J η hJF X,
    replacementIsColimit F S J η hη hJF hηJ X⟩⟩⟩

end

end CategoryTheory.Functor.RightDerived
