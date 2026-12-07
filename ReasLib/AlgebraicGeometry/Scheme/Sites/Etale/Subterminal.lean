module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

/-- The open image of an object of the small étale site. -/
def etaleObjectImage {S : Scheme.{u}} (U : S.Etale) : S.Opens :=
  ⟨Set.range U.hom, U.hom.isOpenMap.isOpen_range⟩

@[simp]
theorem mem_etaleObjectImage {S : Scheme.{u}} (U : S.Etale) (x : S) :
    x ∈ etaleObjectImage U ↔ ∃ y : U.left, U.hom y = x := Iff.rfl

/-- The explicit open in Stacks 04HV: the union of the images of all étale
objects on which the sheaf has a section. This construction needs neither
subterminality nor a choice of a representing open. -/
def etaleSectionLocus {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) : S.Opens :=
  ⨆ (U : S.Etale) (_ : Nonempty (F.obj.obj (Opposite.op U))), etaleObjectImage U

@[simp]
theorem mem_etaleSectionLocus {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (x : S) :
    x ∈ etaleSectionLocus F ↔
      ∃ U : S.Etale, Nonempty (F.obj.obj (Opposite.op U)) ∧
        ∃ y : U.left, U.hom y = x := by
  simp [etaleSectionLocus]

theorem etaleObjectImage_le_sectionLocus {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (h : Nonempty (F.obj.obj (Opposite.op U))) :
    etaleObjectImage U ≤ etaleSectionLocus F :=
  le_iSup_of_le U (le_iSup_of_le h le_rfl)

/-- The locus is the least open containing the image of every object with a section. -/
theorem etaleSectionLocus_le_iff {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (W : S.Opens) :
    etaleSectionLocus F ≤ W ↔
      ∀ U : S.Etale, Nonempty (F.obj.obj (Opposite.op U)) → etaleObjectImage U ≤ W := by
  simp only [etaleSectionLocus, iSup_le_iff]

/-- A morphism of sheaves preserves the existence of sections and hence their locus. -/
theorem etaleSectionLocus_le_of_hom {S : Scheme.{u}}
    {F G : Sheaf S.smallEtaleTopology (Type (u + 1))} (f : F ⟶ G) :
    etaleSectionLocus F ≤ etaleSectionLocus G := by
  apply (etaleSectionLocus_le_iff F _).2
  intro U h
  exact etaleObjectImage_le_sectionLocus G U (h.map (f.hom.app (Opposite.op U)))

/-- Isomorphic sheaves give exactly the same explicit open. -/
theorem etaleSectionLocus_eq_of_iso {S : Scheme.{u}}
    {F G : Sheaf S.smallEtaleTopology (Type (u + 1))} (e : F ≅ G) :
    etaleSectionLocus F = etaleSectionLocus G :=
  le_antisymm (etaleSectionLocus_le_of_hom e.hom) (etaleSectionLocus_le_of_hom e.inv)

/-- Subterminality in the sheaf category implies that each set of sections
has at most one element. The sheafification adjunction retains the universe lift. -/
theorem subsingleton_sections_of_mono_terminal
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    [Mono (terminal.from F)] (U : S.Etale) :
    Subsingleton (F.obj.obj (Opposite.op U)) := by
  let e : (S.smallEtaleTopology.sheafifiedRepresentable U ⟶ F) ≃
      F.obj.obj (Opposite.op U) :=
    ((sheafificationAdjunction S.smallEtaleTopology (Type (u + 1))).homEquiv _ F).trans
      uliftYonedaEquiv
  constructor
  intro x y
  apply e.symm.injective
  apply (cancel_mono (terminal.from F)).1
  exact Subsingleton.elim _ _

/-- Sections of a subterminal sheaf descend along any covering family: all
compatibility conditions hold because the sets of sections are subsingletons. -/
theorem nonempty_sections_of_cover
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    [Mono (terminal.from F)] {I : Type*} {V : S.Etale} {U : I → S.Etale}
    (f : ∀ i, U i ⟶ V) (hf : Sieve.ofArrows U f ∈ S.smallEtaleTopology V)
    (hs : ∀ i, Nonempty (F.obj.obj (Opposite.op (U i)))) :
    Nonempty (F.obj.obj (Opposite.op V)) := by
  classical
  let s : ∀ i, F.obj.obj (Opposite.op (U i)) := fun i => Classical.choice (hs i)
  have hcompat : ∀ ⦃W : S.Etale⦄ ⦃i j : I⦄ (a : W ⟶ U i) (b : W ⟶ U j),
      a ≫ f i = b ≫ f j →
      (↾fun _ : PUnit.{u + 2} => s i) ≫ F.obj.map a.op =
        (↾fun _ : PUnit.{u + 2} => s j) ≫ F.obj.map b.op := by
    intro W i j a b _
    letI := subsingleton_sections_of_mono_terminal F W
    exact ConcreteCategory.hom_ext _ _ (fun _ => Subsingleton.elim _ _)
  obtain ⟨g, _, _⟩ := F.property.existsUnique_amalgamation_ofArrows f hf
    (fun i => ↾fun _ : PUnit.{u + 2} => s i) hcompat
  exact ⟨g PUnit.unit⟩

/-- The canonical arrow from an étale object to its open image. -/
noncomputable def etaleToImage {S : Scheme.{u}} (U : S.Etale) :
    U ⟶ Etale.mk (etaleObjectImage U).ι :=
  MorphismProperty.Over.homMk
    (IsOpenImmersion.lift (etaleObjectImage U).ι U.hom
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩))
    (IsOpenImmersion.lift_fac _ _ _)

/-- The canonical arrow to the open image is an étale covering. -/
theorem etaleToImage_cover {S : Scheme.{u}} (U : S.Etale) :
    Sieve.ofArrows (fun _ : Unit => U) (fun _ => etaleToImage U) ∈
      S.smallEtaleTopology (Etale.mk (etaleObjectImage U).ι) := by
  apply (ofArrows_mem_smallEtaleTopology_iff _).2
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, hy⟩ := x.property
  apply Set.mem_iUnion.mpr
  refine ⟨(), y, ?_⟩
  apply Subtype.ext
  change (etaleObjectImage U).ι ((etaleToImage U).left y) = x.val
  exact (congrArg (fun k : U.left ⟶ S => k y)
    (MorphismProperty.Over.w (etaleToImage U))).trans hy

/-- The descent step in Stacks 04HV: a section on an étale object gives a
section on its open image. Only a proposition is extracted from the sheaf axiom. -/
theorem nonempty_sections_etaleObjectImage
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    [Mono (terminal.from F)] (U : S.Etale)
    (h : Nonempty (F.obj.obj (Opposite.op U))) :
    Nonempty (F.obj.obj (Opposite.op (Etale.mk (etaleObjectImage U).ι))) :=
  nonempty_sections_of_cover F (fun _ : Unit => etaleToImage U)
    (etaleToImage_cover U) (fun _ => h)

/-- Glue the descended sections along the union defining the locus. -/
theorem nonempty_sections_etaleSectionLocus
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) [Mono (terminal.from F)] :
    Nonempty (F.obj.obj (Opposite.op (Etale.mk (etaleSectionLocus F).ι))) := by
  let I := {U : S.Etale // Nonempty (F.obj.obj (Opposite.op U))}
  let f : ∀ i : I, Etale.mk (etaleObjectImage i.1).ι ⟶
      Etale.mk (etaleSectionLocus F).ι := fun i =>
    MorphismProperty.Over.homMk
      (S.homOfLE (etaleObjectImage_le_sectionLocus F i.1 i.2)) (S.homOfLE_ι _)
  apply nonempty_sections_of_cover F f
  · apply (ofArrows_mem_smallEtaleTopology_iff _).2
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨U, h, y, hy⟩ := (mem_etaleSectionLocus F x.val).1 x.property
    apply Set.mem_iUnion.mpr
    refine ⟨⟨U, h⟩, ⟨x.val, ⟨y, hy⟩⟩, ?_⟩
    apply Subtype.ext
    change (etaleSectionLocus F).ι ((f ⟨U, h⟩).left ⟨x.val, ⟨y, hy⟩⟩) = x.val
    exact congrArg (fun k : (etaleObjectImage U : Scheme.{u}) ⟶ S =>
      k ⟨x.val, ⟨y, hy⟩⟩) (MorphismProperty.Over.w (f ⟨U, h⟩))
  · intro i
    exact nonempty_sections_etaleObjectImage F i.1 i.2

/-- The canonical factorization through an open containing the image. -/
noncomputable def etaleToOpen {S : Scheme.{u}} (U : S.Etale) (W : S.Opens)
    (h : etaleObjectImage U ≤ W) : U ⟶ Etale.mk W.ι :=
  MorphismProperty.Over.homMk
    (IsOpenImmersion.lift W.ι U.hom (fun x hx => ⟨⟨x, h hx⟩, rfl⟩))
    (IsOpenImmersion.lift_fac _ _ _)

/-- A subterminal sheaf has a section precisely on the objects mapping into
its explicitly constructed open. -/
theorem nonempty_sections_iff_image_le_locus
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) [Mono (terminal.from F)]
    (U : S.Etale) :
    Nonempty (F.obj.obj (Opposite.op U)) ↔ etaleObjectImage U ≤ etaleSectionLocus F := by
  refine ⟨etaleObjectImage_le_sectionLocus F U, fun h => ?_⟩
  exact (nonempty_sections_etaleSectionLocus F).map
    (F.obj.map (etaleToOpen U (etaleSectionLocus F) h).op)

/-- Maps to an open subscheme over the base are unique. -/
theorem subsingleton_etaleHom_open {S : Scheme.{u}} (U : S.Etale) (W : S.Opens) :
    Subsingleton (U ⟶ Etale.mk W.ι) := by
  constructor
  intro f g
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono W.ι).1
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

/-- The explicit locus represents the subterminal sheaf. The only inverses used
here are the already established sheafification counit and componentwise
bijections between subsingletons. -/
theorem etaleSectionLocus_represents
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) [Mono (terminal.from F)] :
    Nonempty (F ≅ S.smallEtaleTopology.sheafifiedRepresentable
      (Etale.mk (etaleSectionLocus F).ι)) := by
  classical
  obtain ⟨s⟩ := nonempty_sections_etaleSectionLocus F
  let e : F.obj ≅ uliftYoneda.{u + 1}.obj (Etale.mk (etaleSectionLocus F).ι) :=
    NatIso.ofComponents (fun U => by
      letI := subsingleton_sections_of_mono_terminal F U.unop
      letI := subsingleton_etaleHom_open U.unop (etaleSectionLocus F)
      exact Equiv.toIso
        { toFun := fun x => ULift.up (etaleToOpen U.unop (etaleSectionLocus F)
            (etaleObjectImage_le_sectionLocus F U.unop ⟨x⟩))
          invFun := fun f => F.obj.map f.down.op s
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => by
            apply ULift.ext
            exact Subsingleton.elim _ _ }) (by
      intro U V f
      letI := subsingleton_etaleHom_open V.unop (etaleSectionLocus F)
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact Subsingleton.elim _ _)
  exact ⟨(asIso ((sheafificationAdjunction S.smallEtaleTopology
    (Type (u + 1))).counit.app F)).symm ≪≫
      (presheafToSheaf S.smallEtaleTopology (Type (u + 1))).mapIso e⟩

/-- Sheafification of the representable of an open has exactly that open as
its section locus. Local surjectivity of the unit is used only to extract local
maps into the specified open, not to choose a representing object. -/
theorem etaleSectionLocus_sheafifiedRepresentable
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (W : S.Opens) :
    etaleSectionLocus (S.smallEtaleTopology.sheafifiedRepresentable (Etale.mk W.ι)) = W := by
  classical
  let P := uliftYoneda.{u + 1}.obj (Etale.mk W.ι)
  apply le_antisymm
  · apply (etaleSectionLocus_le_iff _ W).2
    intro U h
    obtain ⟨s⟩ := h
    let R := Presheaf.imageSieve (toSheafify S.smallEtaleTopology P) s
    have hR : R ∈ S.smallEtaleTopology U :=
      Presheaf.imageSieve_mem S.smallEtaleTopology (toSheafify S.smallEtaleTopology P) s
    obtain ⟨I, V, f, hV⟩ := R.exists_eq_ofArrows
    have hc := (ofArrows_mem_smallEtaleTopology_iff f).1 (hV ▸ hR)
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ ⋃ i, Set.range (f i).left := by rw [hc]; trivial
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hy
    have hf : R (f i) := by
      rw [hV]
      exact Sieve.ofArrows_mk _ _ i
    obtain ⟨t, _⟩ := hf
    have ht : (V i).hom z ∈ W := by
      rw [← MorphismProperty.Over.w t.down, Scheme.Hom.comp_apply]
      exact (t.down.left z).property
    rw [← hz]
    have he : U.hom ((f i).left z) = (V i).hom z :=
      congrArg (fun k : (V i).left ⟶ S => k z) (MorphismProperty.Over.w (f i))
    exact he.symm ▸ ht
  · have h : Nonempty ((S.smallEtaleTopology.sheafifiedRepresentable
        (Etale.mk W.ι)).obj.obj (Opposite.op (Etale.mk W.ι))) :=
      ⟨(toSheafify S.smallEtaleTopology P).app _ (ULift.up (𝟙 _))⟩
    have := etaleObjectImage_le_sectionLocus
      (S.smallEtaleTopology.sheafifiedRepresentable (Etale.mk W.ι)) (Etale.mk W.ι) h
    intro x hx
    exact this ⟨⟨x, hx⟩, rfl⟩

/-- Any representing open is the explicit section locus. -/
theorem eq_etaleSectionLocus_of_represents
    {S : Scheme.{u}} [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (W : S.Opens)
    (h : Nonempty (F ≅ S.smallEtaleTopology.sheafifiedRepresentable (Etale.mk W.ι))) :
    W = etaleSectionLocus F := by
  obtain ⟨e⟩ := h
  exact (etaleSectionLocus_sheafifiedRepresentable W).symm.trans
    (etaleSectionLocus_eq_of_iso e).symm

/-- A subterminal sheaf on the small étale site of a scheme is represented by a
unique open subscheme. -/
theorem existsUnique_open_of_mono_terminal
    (S : Scheme.{u})
    [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    [Mono (terminal.from F)] :
    ∃! W : S.Opens,
      Nonempty (F ≅
        S.smallEtaleTopology.sheafifiedRepresentable (Scheme.Etale.mk W.ι)) := by
  refine ⟨etaleSectionLocus F, etaleSectionLocus_represents F, ?_⟩
  intro W h
  exact eq_etaleSectionLocus_of_represents F W h

end AlgebraicGeometry.Scheme
