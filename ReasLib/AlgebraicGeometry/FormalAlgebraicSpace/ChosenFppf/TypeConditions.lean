module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.RingTheory.Topology.Adic.Weakly
public import ReasLib.RingTheory.Topology.Adic.Weakly.Characterization
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan

/-!
# Types of affine formal algebraic spaces on a chosen big fppf site

Noetherian, adic, weakly adic, classical, and countably indexed properties of
sheaves on a chosen big fppf site, together with their implication instances.
Adic, weakly adic, and classical presentations use a neighborhood basis of
(weak) ideals of definition. Presentation witnesses remain existential.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v w

namespace AlgebraicGeometry

/-- A directed affine thickening presentation of `X` by stages `Spec(A ⧸ (I λ))`
whose ideals `I λ` are ideals of definition forming a neighborhood basis of
`0`, hence `X` is `Spf(A)` rather than an arbitrary subdiagram, with bonding
maps identified with `Spec` of the canonical quotient maps along reverse
inclusion. -/
def IsIdealOfDefinitionPresentation {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))) : Prop :=
  (∀ i, TopologicalRing.Ideal.IsIdealOfDefinition (I i)) ∧
    (∀ {i j : Λ}, i ≤ j → I j ≤ I i) ∧
      IsDirectedAffineThickeningColimit D X ∧
      (∀ {i j : Λ} (f : i ⟶ j) (hI : I j ≤ I i),
        CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hI)))) ∧
      ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U

/-- An ideal-of-definition presentation unpacks as ideals of definition,
reverse inclusion along morphisms, a directed affine thickening colimit,
commuting quotient squares on stages, and the family being a neighborhood
basis of `0`. -/
theorem isIdealOfDefinitionPresentation_iff {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))) :
    IsIdealOfDefinitionPresentation I D X e ↔
      (∀ i, TopologicalRing.Ideal.IsIdealOfDefinition (I i)) ∧
        (∀ {i j : Λ}, i ≤ j → I j ≤ I i) ∧
          IsDirectedAffineThickeningColimit D X ∧
          (∀ {i j : Λ} (f : i ⟶ j) (hI : I j ≤ I i),
            CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hI)))) ∧
          ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U :=
  Iff.rfl

/-- An ideal-of-definition presentation is a directed affine thickening
colimit. -/
theorem IsIdealOfDefinitionPresentation.isDirectedAffineThickeningColimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {I : Λ → Ideal A} {D : Λ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))}
    (h : IsIdealOfDefinitionPresentation I D X e) :
    IsDirectedAffineThickeningColimit D X := by
  exact h.2.2.1

/-- An ideal-of-definition presentation uses a neighborhood basis of `0`, so
the colimit is `Spf(A)` rather than an arbitrary subdiagram. -/
theorem IsIdealOfDefinitionPresentation.isNeighborhoodBasis
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {I : Λ → Ideal A} {D : Λ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))}
    (h : IsIdealOfDefinitionPresentation I D X e) :
    ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U := by
  exact h.2.2.2.2

/-- A directed affine thickening presentation of `X` by stages `Spec(A ⧸ (I λ))`
whose ideals `I λ` are weak ideals of definition forming a neighborhood basis
of `0`, hence `X` is `Spf(A)` rather than an arbitrary subdiagram, with bonding
maps identified with `Spec` of the canonical quotient maps along reverse
inclusion. -/
def IsWeakIdealOfDefinitionPresentation {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))) : Prop :=
  (∀ i, TopologicalRing.Ideal.IsWeakIdealOfDefinition (I i)) ∧
    (∀ {i j : Λ}, i ≤ j → I j ≤ I i) ∧
      IsDirectedAffineThickeningColimit D X ∧
      (∀ {i j : Λ} (f : i ⟶ j) (hI : I j ≤ I i),
        CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hI)))) ∧
      ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U

/-- A weak-ideal-of-definition presentation unpacks as weak ideals of
definition, reverse inclusion along morphisms, a directed affine thickening
colimit, commuting quotient squares on stages, and the family being a
neighborhood basis of `0`. -/
theorem isWeakIdealOfDefinitionPresentation_iff
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))) :
    IsWeakIdealOfDefinitionPresentation I D X e ↔
      (∀ i, TopologicalRing.Ideal.IsWeakIdealOfDefinition (I i)) ∧
        (∀ {i j : Λ}, i ≤ j → I j ≤ I i) ∧
          IsDirectedAffineThickeningColimit D X ∧
          (∀ {i j : Λ} (f : i ⟶ j) (hI : I j ≤ I i),
            CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hI)))) ∧
          ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U :=
  Iff.rfl

/-- A weak-ideal-of-definition presentation is a directed affine thickening
colimit. -/
theorem IsWeakIdealOfDefinitionPresentation.isDirectedAffineThickeningColimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {I : Λ → Ideal A} {D : Λ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))}
    (h : IsWeakIdealOfDefinitionPresentation I D X e) :
    IsDirectedAffineThickeningColimit D X := by
  exact h.2.2.1

/-- A weak-ideal-of-definition presentation uses a neighborhood basis of `0`,
so the colimit is `Spf(A)` rather than an arbitrary subdiagram. -/
theorem IsWeakIdealOfDefinitionPresentation.isNeighborhoodBasis
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {I : Λ → Ideal A} {D : Λ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i)))}
    (h : IsWeakIdealOfDefinitionPresentation I D X e) :
    ∀ U ∈ nhds (0 : A), ∃ i, (I i : Set A) ⊆ U := by
  exact h.2.2.2.2

/-- Quotient presentations with canonical bonding maps have surjective
inverse-limit projections: a lift to the common ring gives a compatible
family at every stage. -/
theorem IsSurjectiveLimitGlobalSections.of_quotientPresentation
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {A : Type u} [CommRing A]
    {Λ : Type (max u v)} [Preorder Λ]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ I i)))
    (hI : ∀ {i j : Λ}, i ≤ j → I j ≤ I i)
    (he : ∀ {i j : Λ} (f : i ⟶ j),
      CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (hI (leOfHom f)))))) :
    IsSurjectiveLimitGlobalSections D := by
  let g (i : Λ) : CommRingCat.of A ⟶
      Γ((𝒮.bigAffineToScheme S).obj (D.obj i), ⊤) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (I i)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I i))).inv ≫ (e i).hom.appTop
  have hg (i : Λ) : Function.Surjective (g i) := by
    have heSurj : Function.Surjective (e i).hom.appTop := by
      intro x
      refine ⟨(e i).inv.appTop x, ?_⟩
      change ((e i).inv.appTop ≫ (e i).hom.appTop) x = x
      rw [← Scheme.Hom.comp_appTop, (e i).hom_inv_id]
      rfl
    intro x
    obtain ⟨y, hy⟩ := heSurj x
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I i))).inv).2 y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨a, ?_⟩
    change (e i).hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I i))).inv (Ideal.Quotient.mk (I i) a)) = x
    rw [ha, hz, hy]
  have hcompat {i j : Λ} (f : i ⟶ j) :
      g j ≫ ((𝒮.bigAffineToScheme S).map (D.map f)).appTop = g i := by
    have hw := congrArg Scheme.Hom.appTop (he f).w
    simp only [Scheme.Hom.comp_appTop] at hw
    dsimp [g]
    rw [Category.assoc, Category.assoc, hw,
      ← Category.assoc (Scheme.ΓSpecIso _).inv,
      ← Scheme.ΓSpecIso_inv_naturality]
    simp only [← Category.assoc]
    congr 2
  intro i x
  obtain ⟨a, ha⟩ := hg i x
  refine ⟨fun j => g j a, ?_, ha⟩
  intro j k f
  exact congrArg (fun t => t a) (hcompat f)

/-- A sequential quotient presentation with canonical bonding maps is
McQuillan. Reindexing by a universe lift puts the sequence in the chosen
site's index universe without changing its colimit. -/
theorem IsMcQuillan.of_natQuotientPresentation
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    {A : Type u} [CommRing A]
    (I : ℕ → Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ I i)))
    (hI : ∀ {i j : ℕ}, i ≤ j → I j ≤ I i)
    (he : ∀ {i j : ℕ} (f : i ⟶ j),
      CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (hI (leOfHom f))))))
    (h : IsNatDirectedAffineThickeningColimit D X) : IsMcQuillan X := by
  letI : Preorder (CategoryTheory.AsSmall.{max u v} ℕ) :=
    Preorder.lift (fun n : CategoryTheory.AsSmall.{max u v} ℕ => ULift.down n)
  letI : Category (CategoryTheory.AsSmall.{max u v} ℕ) := Preorder.smallCategory _
  let downF : CategoryTheory.AsSmall.{max u v} ℕ ⥤ ℕ :=
    { obj := fun n => ULift.down n
      map := fun {i j} f => homOfLE (by
        change ULift.down i ≤ ULift.down j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let upF : ℕ ⥤ CategoryTheory.AsSmall.{max u v} ℕ :=
    { obj := fun n => ULift.up n
      map := fun {i j} f => homOfLE (by
        change ULift.up i ≤ ULift.up j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let eSmall : CategoryTheory.AsSmall.{max u v} ℕ ≌ ℕ :=
    { functor := downF
      inverse := upF
      unitIso := NatIso.ofComponents (fun n => eqToIso (ULift.ext _ _ rfl))
      counitIso := NatIso.ofComponents (fun n => Iso.refl n) }
  letI : IsDirected (CategoryTheory.AsSmall.{max u v} ℕ) (· ≤ ·) :=
    ⟨fun a b => ⟨ULift.up (max (ULift.down a) (ULift.down b)), by
      change ULift.down a ≤ max (ULift.down a) (ULift.down b)
      exact le_max_left _ _, by
      change ULift.down b ≤ max (ULift.down a) (ULift.down b)
      exact le_max_right _ _⟩⟩
  let D' := downF ⋙ D
  let I' : CategoryTheory.AsSmall.{max u v} ℕ → Ideal A := fun n => I (ULift.down n)
  let e' : ∀ n, ((𝒮.bigAffineToScheme S).obj (D'.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I' n)) := fun n => e (ULift.down n)
  have hcolim : IsDirectedAffineThickeningColimit D' X := by
    rcases h with ⟨hthick, c, ⟨hc⟩, hX⟩
    exact ⟨⟨ULift.up 0⟩, fun f => hthick (downF.map f),
      c.whisker downF, ⟨hc.whiskerEquivalence eSmall⟩, hX⟩
  letI : IsAffineFormalAlgebraicSpace X :=
    { exists_colimit := ⟨_, inferInstance, inferInstance, D', hcolim⟩ }
  exact
    { exists_surjective_limit_colimit :=
        ⟨_, inferInstance, inferInstance, D', hcolim,
          IsSurjectiveLimitGlobalSections.of_quotientPresentation I' D' e'
            (fun hij => hI hij) (fun f => he (downF.map f))⟩ }

/-- A constant diagram of an affine object, indexed by a preorder with a
least element, presents its sheafified representable by affine thickenings. -/
theorem exists_constantAffineThickeningColimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (Λ : Type w) [Preorder Λ] (i₀ : Λ) (hi₀ : ∀ i, i₀ ≤ i)
    (U : 𝒮.bigAffineSite S) :
    (∀ {i j : Λ} (f : i ⟶ j),
      IsThickening ((𝒮.bigAffineToScheme S).map (((Functor.const Λ).obj U).map f))) ∧
    ∃ c : Cocone ((Functor.const Λ).obj U ⋙ 𝒮.bigAffineInclusion S ⋙
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor),
      Nonempty (IsColimit c) ∧
        Nonempty (((𝒮.bigTopology S).sheafifiedRepresentable
          ((𝒮.bigAffineInclusion S).obj U)) ≅ c.pt) := by
  let c : Cocone ((Functor.const Λ).obj U ⋙ 𝒮.bigAffineInclusion S ⋙
      (𝒮.bigTopology S).sheafifiedRepresentableFunctor) :=
    { pt := (𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)
      ι := { app := fun _ => 𝟙 _
             naturality := by
               intro i j f
               change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
                 ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
               rw [(𝒮.bigAffineInclusion S).map_id,
                 (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map_id] } }
  have hc : IsColimit c :=
    { desc := fun s => s.ι.app i₀
      fac := by
        intro s j
        have hw := s.w (homOfLE (hi₀ j))
        change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
          ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ s.ι.app j = s.ι.app i₀ at hw
        rw [(𝒮.bigAffineInclusion S).map_id,
          (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map_id,
          Category.id_comp] at hw
        change 𝟙 _ ≫ s.ι.app i₀ = s.ι.app j
        exact (Category.id_comp _).trans hw.symm
      uniq := by
        intro s m hm
        have h0 := hm i₀
        change 𝟙 _ ≫ m = s.ι.app i₀ at h0
        exact (Category.id_comp m).symm.trans h0 }
  refine ⟨?_, c, ⟨hc⟩, ⟨Iso.refl _⟩⟩
  intro i j f
  change IsThickening ((𝒮.bigAffineToScheme S).map (𝟙 U))
  rw [CategoryTheory.Functor.map_id]
  exact { toIsClosedImmersion := inferInstance, toSurjective := inferInstance }

/-- An affine formal algebraic space is Noetherian when it is McQuillan and
arises as the `ℕ`-indexed colimit of `Spec(A ⧸ I ^ (n + 1))` for an adic
Noetherian ring `A`. -/
class IsNoetherianAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsMcQuillan X where
  /-- There is an adic Noetherian presentation of `X` by successive quotients
  of an ideal of definition. -/
  exists_noetherian_adic_presentation :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (_ : IsNoetherianRing A) (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
        Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
        IsAdicPowerPresentation I D X e

namespace IsNoetherianAffine

/-- A sheaf satisfying the fixed-site presentation condition is a Noetherian
affine formal algebraic space if it has an adic Noetherian `ℕ`-indexed
presentation whose transitions are the canonical power quotients. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [AlgebraicGeometry.ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    (A : Type u) [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    [IsNoetherianRing A] (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1))))
    (h : IsAdicPowerPresentation I D X e) : IsNoetherianAffine X := by
  letI : IsMcQuillan X := IsMcQuillan.of_natQuotientPresentation
    (fun n => I ^ (n + 1)) D e
    (fun hij => Ideal.pow_le_pow_right (Nat.succ_le_succ hij))
    (fun f => h.2.2.2 f) h.2.2.1
  exact ⟨⟨A, inferInstance, inferInstance, inferInstance, inferInstance, I, D, e, h⟩⟩

/-- A Noetherian affine formal algebraic space admits an adic Noetherian
`ℕ`-indexed presentation by successive quotients. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsNoetherianAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (_ : IsNoetherianRing A) (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
        Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
        IsAdicPowerPresentation I D X e :=
  IsNoetherianAffine.exists_noetherian_adic_presentation

/-- An affine formal algebraic space is Noetherian iff it is McQuillan and
admits an adic Noetherian `ℕ`-indexed presentation by successive quotients. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsNoetherianAffine X ↔
      IsMcQuillan X ∧
        ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
          (_ : IsAdicRing A) (_ : IsNoetherianRing A) (I : Ideal A)
          (D : ℕ ⥤ 𝒮.bigAffineSite S)
          (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
            Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
            IsAdicPowerPresentation I D X e := by
  constructor
  · intro h
    exact ⟨h.toIsMcQuillan, h.exists_noetherian_adic_presentation⟩
  · rintro ⟨hMcQ, hPresentation⟩
    letI : IsMcQuillan X := hMcQ
    exact ⟨hPresentation⟩

/-- The sheafified representable of a Noetherian affine object of
`(Sch/S)_fppf` is a Noetherian affine formal algebraic space. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S)
    [IsNoetherian ((𝒮.bigAffineToScheme S).obj U)] :
    IsNoetherianAffine
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  let A := Γ((𝒮.bigAffineToScheme S).obj U, ⊤)
  letI : IsAffine ((𝒮.bigAffineToScheme S).obj U) := U.property
  letI : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : IsAdicRing A :=
    { exists_ideal_isAdicComplete := ⟨⊥, is_bot_adic_iff.mpr inferInstance, inferInstance⟩ }
  let D : ℕ ⥤ 𝒮.bigAffineSite S := (Functor.const ℕ).obj U
  have hpow (n : ℕ) : (⊥ : Ideal A) ^ (n + 1) = ⊥ := by simp
  let e₀ : ((𝒮.bigAffineToScheme S).obj U) ≅ Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A))) :=
    Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (RingEquiv.quotientBot A).toCommRingCatIso.op
  let e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A) ^ (n + 1))) :=
    fun n => e₀ ≪≫ Scheme.Spec.mapIso (Ideal.quotEquivOfEq (hpow n)).toCommRingCatIso.op
  apply IsNoetherianAffine.of A ⊥ D e
  refine ⟨Submodule.fg_bot, ?_, ?_, ?_⟩
  · refine ⟨isOpen_discrete _, (fun V hV => ⟨1, ?_⟩), inferInstance, inferInstance⟩
    simpa using (show (0 : A) ∈ V from mem_of_mem_nhds hV)
  · exact exists_constantAffineThickeningColimit ℕ 0 Nat.zero_le U
  · intro i j f
    constructor
    change (𝒮.bigAffineToScheme S).map (𝟙 U) ≫ (e j).hom =
      (e i).hom ≫ Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow (⊥ : Ideal A) (Nat.succ_le_succ (leOfHom f))))
    rw [(𝒮.bigAffineToScheme S).map_id, Category.id_comp]
    have hq : CommRingCat.ofHom
        (Ideal.Quotient.factorPow (⊥ : Ideal A) (Nat.succ_le_succ (leOfHom f))) ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq (hpow i)).toRingHom =
        CommRingCat.ofHom (Ideal.quotEquivOfEq (hpow j)).toRingHom := by
      ext a
      change Ideal.quotEquivOfEq (hpow i)
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f)))
          (Ideal.Quotient.mk _ a)) =
        Ideal.quotEquivOfEq (hpow j) (Ideal.Quotient.mk _ a)
      rw [Ideal.Quotient.factor_mk, Ideal.quotEquivOfEq_mk, Ideal.quotEquivOfEq_mk]
    change e₀.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (hpow j)).toRingHom) =
      (e₀.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (hpow i)).toRingHom)) ≫ _
    rw [Category.assoc, ← Spec.map_comp, hq]

end IsNoetherianAffine

/-- An affine formal algebraic space is adic when it is McQuillan and arises as
`Spf(A)` for an adic ring `A`: a directed colimit of `Spec(A ⧸ I)` along a
neighborhood basis of ideals of definition. -/
class IsAdicAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsMcQuillan X where
  /-- There is an adic presentation of `X` by `Spec(A ⧸ I)` as `I` runs over a
  neighborhood basis of ideals of definition, hence `X` is `Spf(A)`. -/
  exists_adic_presentation :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsIdealOfDefinitionPresentation I D X e

namespace IsAdicAffine

/-- A sheaf satisfying the fixed-site presentation condition is an adic
affine formal algebraic space if it has a directed presentation
`Spec(A ⧸ (I λ))` for a neighborhood basis of ideals of definition of an adic
ring, hence `X` is `Spf(A)`. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [AlgebraicGeometry.ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    (A : Type u) [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i))))
    (h : IsIdealOfDefinitionPresentation I D X e) : IsAdicAffine X := by
  letI : IsAffineFormalAlgebraicSpace X :=
    { exists_colimit := ⟨Λ, inferInstance, inferInstance, D, h.2.2.1⟩ }
  letI : IsMcQuillan X :=
    { exists_surjective_limit_colimit :=
        ⟨Λ, inferInstance, inferInstance, D, h.2.2.1,
          IsSurjectiveLimitGlobalSections.of_quotientPresentation I D e h.2.1
            (fun f => h.2.2.2.1 f (h.2.1 (leOfHom f)))⟩ }
  exact ⟨⟨A, inferInstance, inferInstance, inferInstance, Λ,
    inferInstance, inferInstance, I, D, e, h⟩⟩

/-- An adic affine formal algebraic space admits a directed presentation by
`Spec(A ⧸ I)` for a neighborhood basis of ideals of definition of an adic
ring, hence as `Spf(A)`. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsAdicAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsIdealOfDefinitionPresentation I D X e :=
  IsAdicAffine.exists_adic_presentation

/-- An affine formal algebraic space is adic iff it is McQuillan and admits a
directed presentation by `Spec(A ⧸ I)` for a neighborhood basis of ideals of
definition of an adic ring, hence as `Spf(A)`. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsAdicAffine X ↔
      IsMcQuillan X ∧
        ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
          (_ : IsAdicRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
          (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
          (D : Λ ⥤ 𝒮.bigAffineSite S)
          (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
            Spec (CommRingCat.of (A ⧸ (I i)))),
            IsIdealOfDefinitionPresentation I D X e := by
  constructor
  · intro h
    exact ⟨h.toIsMcQuillan, h.exists_adic_presentation⟩
  · rintro ⟨hMcQ, hPresentation⟩
    letI : IsMcQuillan X := hMcQ
    exact ⟨hPresentation⟩

/-- The sheafified representable of an affine object of `(Sch/S)_fppf` is
adic. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsAdicAffine
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  let A := Γ((𝒮.bigAffineToScheme S).obj U, ⊤)
  letI : IsAffine ((𝒮.bigAffineToScheme S).obj U) := U.property
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : IsAdicRing A :=
    { exists_ideal_isAdicComplete := ⟨⊥, is_bot_adic_iff.mpr inferInstance, inferInstance⟩ }
  let Λ := PUnit.{max u v + 1}
  let I : Λ → Ideal A := fun _ => ⊥
  let D : Λ ⥤ 𝒮.bigAffineSite S := (Functor.const Λ).obj U
  let e₀ : ((𝒮.bigAffineToScheme S).obj U) ≅ Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A))) :=
    Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (RingEquiv.quotientBot A).toCommRingCatIso.op
  apply IsAdicAffine.of A I D (fun _ => e₀)
  refine ⟨?_, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro i
    refine ⟨isOpen_discrete _, (fun V hV => ⟨1, ?_⟩), inferInstance, inferInstance⟩
    simpa [I] using (show (0 : A) ∈ V from mem_of_mem_nhds hV)
  · exact ⟨⟨PUnit.unit⟩, exists_constantAffineThickeningColimit Λ PUnit.unit (fun _ => PUnit.le _ _) U⟩
  · intro i j f hI
    constructor
    change (𝒮.bigAffineToScheme S).map (𝟙 U) ≫ e₀.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (le_refl (⊥ : Ideal A))))
    rw [(𝒮.bigAffineToScheme S).map_id, Ideal.Quotient.factor_eq,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  · intro V hV
    exact ⟨PUnit.unit, fun x hx => (Ideal.mem_bot.mp hx) ▸ mem_of_mem_nhds hV⟩

end IsAdicAffine

/-- An affine formal algebraic space is weakly adic when it is McQuillan and
arises as `Spf(A)` for a weakly adic ring `A`: a directed colimit of
`Spec(A ⧸ I)` along a neighborhood basis of weak ideals of definition. -/
class IsWeaklyAdicAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsMcQuillan X where
  /-- There is a weakly adic presentation of `X` by `Spec(A ⧸ I)` as `I` runs
  over a neighborhood basis of weak ideals of definition, hence `X` is
  `Spf(A)`. -/
  exists_weakly_adic_presentation :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : IsWeaklyAdicRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
      (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
      (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsWeakIdealOfDefinitionPresentation I D X e

namespace IsWeaklyAdicAffine

/-- A sheaf satisfying the fixed-site presentation condition is a weakly
adic affine formal algebraic space if it has a directed presentation
`Spec(A ⧸ (I λ))` for a neighborhood basis of weak ideals of definition of a
weakly adic ring, hence `X` is `Spf(A)`. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [AlgebraicGeometry.ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    (A : Type u) [CommRing A] [TopologicalSpace A] [IsWeaklyAdicRing A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i))))
    (h : IsWeakIdealOfDefinitionPresentation I D X e) :
    IsWeaklyAdicAffine X := by
  letI : IsAffineFormalAlgebraicSpace X :=
    { exists_colimit := ⟨Λ, inferInstance, inferInstance, D, h.2.2.1⟩ }
  letI : IsMcQuillan X :=
    { exists_surjective_limit_colimit :=
        ⟨Λ, inferInstance, inferInstance, D, h.2.2.1,
          IsSurjectiveLimitGlobalSections.of_quotientPresentation I D e h.2.1
            (fun f => h.2.2.2.1 f (h.2.1 (leOfHom f)))⟩ }
  exact ⟨⟨A, inferInstance, inferInstance, inferInstance, Λ,
    inferInstance, inferInstance, I, D, e, h⟩⟩

/-- A weakly adic affine formal algebraic space admits a directed presentation
by `Spec(A ⧸ I)` for a neighborhood basis of weak ideals of definition of a
weakly adic ring, hence as `Spf(A)`. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsWeaklyAdicAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : IsWeaklyAdicRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
      (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
      (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsWeakIdealOfDefinitionPresentation I D X e :=
  IsWeaklyAdicAffine.exists_weakly_adic_presentation

/-- An affine formal algebraic space is weakly adic iff it is McQuillan and
admits a directed presentation by `Spec(A ⧸ I)` for a neighborhood basis of
weak ideals of definition of a weakly adic ring, hence as `Spf(A)`. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsWeaklyAdicAffine X ↔
      IsMcQuillan X ∧
        ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
          (_ : IsWeaklyAdicRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
          (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
          (D : Λ ⥤ 𝒮.bigAffineSite S)
          (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
            Spec (CommRingCat.of (A ⧸ (I i)))),
            IsWeakIdealOfDefinitionPresentation I D X e := by
  constructor
  · intro h
    exact ⟨h.toIsMcQuillan, h.exists_weakly_adic_presentation⟩
  · rintro ⟨hMcQ, hPresentation⟩
    letI : IsMcQuillan X := hMcQ
    exact ⟨hPresentation⟩

/-- The sheafified representable of an affine object of `(Sch/S)_fppf` is
weakly adic. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsWeaklyAdicAffine
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  obtain ⟨A, hA, hTop, hAdic, Λ, hPre, hDir, I, D, e, h⟩ :=
    IsAdicAffine.spec ((𝒮.bigTopology S).sheafifiedRepresentable
      ((𝒮.bigAffineInclusion S).obj U))
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsAdicRing A := hAdic
  letI : Preorder Λ := hPre
  letI : IsDirected Λ (· ≤ ·) := hDir
  apply IsWeaklyAdicAffine.of A I D e
  refine ⟨?_, h.2⟩
  intro i
  exact TopologicalRing.Ideal.IsIdealOfDefinition.isWeakIdealOfDefinition (h.1 i)

end IsWeaklyAdicAffine

/-- An affine formal algebraic space is classical when it is McQuillan and
arises as `Spf(A)` for an admissible ring `A`: a directed colimit of
`Spec(A ⧸ I)` along a neighborhood basis of ideals of definition. -/
class IsClassicalAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsMcQuillan X where
  /-- There is a classical presentation of `X` by `Spec(A ⧸ I)` as `I` runs
  over a neighborhood basis of ideals of definition of an admissible ring,
  hence `X` is `Spf(A)`. -/
  exists_classical_presentation :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : IsAdmissibleRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
      (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
      (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsIdealOfDefinitionPresentation I D X e

namespace IsClassicalAffine

/-- A sheaf satisfying the fixed-site presentation condition is a classical
affine formal algebraic space if it has a directed presentation
`Spec(A ⧸ (I λ))` for a neighborhood basis of ideals of definition of an
admissible ring, hence `X` is `Spf(A)`. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [AlgebraicGeometry.ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    (A : Type u) [CommRing A] [TopologicalSpace A] [IsAdmissibleRing A]
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (I : Λ → Ideal A) (D : Λ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
      Spec (CommRingCat.of (A ⧸ (I i))))
    (h : IsIdealOfDefinitionPresentation I D X e) :
    IsClassicalAffine X := by
  letI : IsAffineFormalAlgebraicSpace X :=
    { exists_colimit := ⟨Λ, inferInstance, inferInstance, D, h.2.2.1⟩ }
  letI : IsMcQuillan X :=
    { exists_surjective_limit_colimit :=
        ⟨Λ, inferInstance, inferInstance, D, h.2.2.1,
          IsSurjectiveLimitGlobalSections.of_quotientPresentation I D e h.2.1
            (fun f => h.2.2.2.1 f (h.2.1 (leOfHom f)))⟩ }
  exact ⟨⟨A, inferInstance, inferInstance, inferInstance, Λ,
    inferInstance, inferInstance, I, D, e, h⟩⟩

/-- A classical affine formal algebraic space admits a directed presentation by
`Spec(A ⧸ I)` for a neighborhood basis of ideals of definition of an
admissible ring, hence as `Spf(A)`. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsClassicalAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : IsAdmissibleRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
      (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
      (D : Λ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
        Spec (CommRingCat.of (A ⧸ (I i)))),
        IsIdealOfDefinitionPresentation I D X e :=
  IsClassicalAffine.exists_classical_presentation

/-- An affine formal algebraic space is classical iff it is McQuillan and
admits a directed presentation by `Spec(A ⧸ I)` for a neighborhood basis of
ideals of definition of an admissible ring, hence as `Spf(A)`. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsClassicalAffine X ↔
      IsMcQuillan X ∧
        ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
          (_ : IsAdmissibleRing A) (Λ : Type (max u v)) (_ : Preorder Λ)
          (_ : IsDirected Λ (· ≤ ·)) (I : Λ → Ideal A)
          (D : Λ ⥤ 𝒮.bigAffineSite S)
          (e : ∀ i, ((𝒮.bigAffineToScheme S).obj (D.obj i)) ≅
            Spec (CommRingCat.of (A ⧸ (I i)))),
            IsIdealOfDefinitionPresentation I D X e := by
  constructor
  · intro h
    exact ⟨h.toIsMcQuillan, h.exists_classical_presentation⟩
  · rintro ⟨hMcQ, hPresentation⟩
    letI : IsMcQuillan X := hMcQ
    exact ⟨hPresentation⟩

/-- The sheafified representable of an affine object of `(Sch/S)_fppf` is
classical. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsClassicalAffine
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  obtain ⟨A, hA, hTop, hAdic, Λ, hPre, hDir, I, D, e, h⟩ :=
    IsAdicAffine.spec ((𝒮.bigTopology S).sheafifiedRepresentable
      ((𝒮.bigAffineInclusion S).obj U))
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsAdicRing A := hAdic
  letI : Preorder Λ := hPre
  letI : IsDirected Λ (· ≤ ·) := hDir
  exact IsClassicalAffine.of A I D e h

end IsClassicalAffine

/-- An affine formal algebraic space is countably indexed when it is a
sequential colimit of affine thickenings, equivalently a directed affine
thickening colimit whose index type is countable. -/
class IsCountablyIndexedAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsAffineFormalAlgebraicSpace X where
  /-- There is an `ℕ`-indexed directed affine thickening presentation of
  `X`. -/
  exists_nat_colimit :
    ∃ D : ℕ ⥤ 𝒮.bigAffineSite S, IsNatDirectedAffineThickeningColimit D X

namespace IsCountablyIndexedAffine

/-- Exhibit a countably indexed affine formal algebraic space by an
`ℕ`-indexed directed affine thickening colimit. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [IsAffineFormalAlgebraicSpace X] (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (h : IsNatDirectedAffineThickeningColimit D X) :
    IsCountablyIndexedAffine X := by
  exact ⟨⟨D, h⟩⟩

/-- A countably indexed affine formal algebraic space admits an `ℕ`-indexed
directed affine thickening presentation. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsCountablyIndexedAffine X] :
    ∃ D : ℕ ⥤ 𝒮.bigAffineSite S, IsNatDirectedAffineThickeningColimit D X :=
  IsCountablyIndexedAffine.exists_nat_colimit

/-- An affine formal algebraic space is countably indexed iff it admits an
`ℕ`-indexed directed affine thickening presentation. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsCountablyIndexedAffine X ↔
      IsAffineFormalAlgebraicSpace X ∧
        ∃ D : ℕ ⥤ 𝒮.bigAffineSite S, IsNatDirectedAffineThickeningColimit D X := by
  constructor
  · intro h
    exact ⟨h.toIsAffineFormalAlgebraicSpace, h.exists_nat_colimit⟩
  · rintro ⟨hAff, hPresentation⟩
    letI : IsAffineFormalAlgebraicSpace X := hAff
    exact ⟨hPresentation⟩

/-- The sheafified representable of an affine object of `(Sch/S)_fppf` is
countably indexed, via the constant sequential system. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsCountablyIndexedAffine
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  let D : ℕ ⥤ 𝒮.bigAffineSite S := (Functor.const ℕ).obj U
  let c : Cocone (D ⋙ 𝒮.bigAffineInclusion S ⋙
      (𝒮.bigTopology S).sheafifiedRepresentableFunctor) :=
    { pt := (𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)
      ι := { app := fun _ => 𝟙 _
             naturality := by
               intro i j f
               change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
                 ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
               rw [(𝒮.bigAffineInclusion S).map_id,
                 (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map_id] } }
  have hc : IsColimit c :=
    { desc := fun s => s.ι.app 0
      fac := by
        intro s j
        have hw := s.w (homOfLE (Nat.zero_le j))
        change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
          ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ s.ι.app j = s.ι.app 0 at hw
        rw [(𝒮.bigAffineInclusion S).map_id,
          (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map_id,
          Category.id_comp] at hw
        change 𝟙 _ ≫ s.ι.app 0 = s.ι.app j
        exact (Category.id_comp _).trans hw.symm
      uniq := by
        intro s m hm
        have h0 := hm 0
        change 𝟙 _ ≫ m = s.ι.app 0 at h0
        exact (Category.id_comp m).symm.trans h0 }
  apply IsCountablyIndexedAffine.of D
  refine ⟨?_, c, ⟨hc⟩, ⟨Iso.refl _⟩⟩
  intro i j f
  change IsThickening ((𝒮.bigAffineToScheme S).map (𝟙 U))
  rw [CategoryTheory.Functor.map_id]
  exact { toIsClosedImmersion := inferInstance, toSurjective := inferInstance }

end IsCountablyIndexedAffine

/-- A Noetherian affine formal algebraic space is adic*. -/
instance IsAdicStar.of_isNoetherianAffine {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsNoetherianAffine X] : IsAdicStar X := by
  obtain ⟨A, hA, hTop, hAdic, hNoeth, I, D, e, h⟩ :=
    IsNoetherianAffine.spec X
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsAdicRing A := hAdic
  letI : IsNoetherianRing A := hNoeth
  exact IsAdicStar.of A I D e h

/-- An adic* affine formal algebraic space is adic. -/
instance IsAdicAffine.of_isAdicStar {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsAdicStar X] : IsAdicAffine X := by
  obtain ⟨A, hA, hTop, hAdic, I, D, e, h⟩ := IsAdicStar.spec X
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsAdicRing A := hAdic
  letI : Preorder (CategoryTheory.AsSmall.{max u v} ℕ) :=
    Preorder.lift (fun n : CategoryTheory.AsSmall.{max u v} ℕ => ULift.down n)
  letI : Category (CategoryTheory.AsSmall.{max u v} ℕ) :=
    Preorder.smallCategory _
  let downF : CategoryTheory.AsSmall.{max u v} ℕ ⥤ ℕ :=
    { obj := fun n => ULift.down n
      map := fun {i j} f => CategoryTheory.homOfLE (by
        change ULift.down i ≤ ULift.down j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let upF : ℕ ⥤ CategoryTheory.AsSmall.{max u v} ℕ :=
    { obj := fun n => ULift.up n
      map := fun {i j} f => CategoryTheory.homOfLE (by
        change ULift.up i ≤ ULift.up j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let eSmall : CategoryTheory.AsSmall.{max u v} ℕ ≌ ℕ :=
    { functor := downF
      inverse := upF
      unitIso := NatIso.ofComponents (fun n => eqToIso (ULift.ext _ _ rfl))
      counitIso := NatIso.ofComponents (fun n => Iso.refl n) }
  letI : IsDirected (CategoryTheory.AsSmall.{max u v} ℕ) (· ≤ ·) :=
    ⟨fun a b =>
      ⟨eSmall.inverse.obj (max (ULift.down a) (ULift.down b)), by
          change ULift.down a ≤ max (ULift.down a) (ULift.down b)
          exact le_max_left _ _, by
          change ULift.down b ≤ max (ULift.down a) (ULift.down b)
          exact le_max_right _ _⟩⟩
  let D' : CategoryTheory.AsSmall.{max u v} ℕ ⥤ 𝒮.bigAffineSite S :=
    { obj := fun n => D.obj (ULift.down n)
      map := fun {i j} f => D.map (downF.map f)
      map_id := by intro n; rw [downF.map_id, D.map_id]
      map_comp := by intros; rw [downF.map_comp, D.map_comp] }
  let I' : CategoryTheory.AsSmall.{max u v} ℕ → Ideal A := fun n => I ^ (ULift.down n + 1)
  let e' : ∀ n : CategoryTheory.AsSmall.{max u v} ℕ,
      ((𝒮.bigAffineToScheme S).obj (D'.obj n)) ≅
        Spec (CommRingCat.of (A ⧸ I' n)) := fun n => e (ULift.down n)
  have hIadic : IsAdic I :=
    TopologicalRing.Ideal.IsIdealOfDefinition.isAdic h.2.1
  have hPresentation :
      IsIdealOfDefinitionPresentation (𝒮 := 𝒮) (S := S) (A := A)
        (Λ := CategoryTheory.AsSmall.{max u v} ℕ) I' D' X e' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine ⟨(isAdic_iff.mp hIadic).1 (ULift.down n + 1), ?_, inferInstance, inferInstance⟩
      intro U hU
      obtain ⟨m, hm⟩ := (isAdic_iff.mp hIadic).2 U hU
      refine ⟨m, ?_⟩
      simpa [I', pow_mul] using (Set.Subset.trans
        (show ((I ^ ((ULift.down n + 1) * m) : Ideal A) : Set A) ⊆
            ((I ^ m : Ideal A) : Set A) from
          fun x hx => Ideal.pow_le_pow_right
            (Nat.le_mul_of_pos_left m (Nat.succ_pos (ULift.down n))) hx) hm)
    · intro i j hij
      change ULift.down i ≤ ULift.down j at hij
      exact Ideal.pow_le_pow_right (Nat.succ_le_succ hij)
    · have hNat := IsAdicPowerPresentation.isNatDirectedAffineThickeningColimit h
      rcases hNat with ⟨hthick, ⟨c, hc, hX⟩⟩
      rcases hc with ⟨hc⟩
      refine ⟨⟨eSmall.inverse.obj 0⟩, ?_, ?_⟩
      · intro i j f
        simpa [D', downF, eSmall] using hthick (eSmall.functor.map f)
      · refine ⟨c.whisker eSmall.functor, ⟨hc.whiskerEquivalence eSmall⟩, hX⟩
    · intro i j f hI'
      convert h.commSq (eSmall.functor.map f) using 1 <;>
        simp [D', downF, I', e', eSmall, Ideal.Quotient.factorPow]
    · intro U hU
      obtain ⟨m, hm⟩ := (isAdic_iff.mp hIadic).2 U hU
      refine ⟨eSmall.inverse.obj m, ?_⟩
      simpa [I'] using (Set.Subset.trans
        (show ((I ^ (m + 1) : Ideal A) : Set A) ⊆ ((I ^ m : Ideal A) : Set A) from
          fun x hx => Ideal.pow_le_pow_right m.le_succ hx) hm)
  exact IsAdicAffine.of A I' D' e' hPresentation

/-- An adic affine formal algebraic space is weakly adic. -/
instance IsWeaklyAdicAffine.of_isAdicAffine {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsAdicAffine X] : IsWeaklyAdicAffine X := by
  obtain ⟨A, hA, hTop, hAdic, Λ, hPre, hDir, I, D, e, h⟩ :=
    IsAdicAffine.spec X
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsAdicRing A := hAdic
  letI : Preorder Λ := hPre
  letI : IsDirected Λ (· ≤ ·) := hDir
  letI : IsWeaklyAdicRing A := inferInstance
  have h' : IsWeakIdealOfDefinitionPresentation I D X e := by
    refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    intro i
    exact TopologicalRing.Ideal.IsIdealOfDefinition.isWeakIdealOfDefinition (h.1 i)
  exact IsWeaklyAdicAffine.of A I D e h'

/-- A weakly adic affine formal algebraic space is classical. -/
instance IsClassicalAffine.of_isWeaklyAdicAffine {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsWeaklyAdicAffine X] : IsClassicalAffine X := by
  obtain ⟨A, hA, hTop, hAdic, Λ, hPre, hDir, I, D, e, h⟩ := IsWeaklyAdicAffine.spec X
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsWeaklyAdicRing A := hAdic
  letI : Preorder Λ := hPre
  letI : IsDirected Λ (· ≤ ·) := hDir
  obtain ⟨J, hJ⟩ := IsPreadmissibleRing.exists_ideal_isIdealOfDefinition (R := A)
  obtain ⟨i₀, hi₀⟩ := h.2.2.2.2 J (hJ.1.mem_nhds J.zero_mem)
  let Λ' := {j : Λ // i₀ ≤ j}
  letI : IsDirected Λ' (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a.val b.val
    exact ⟨⟨c, a.property.trans hac⟩, hac, hbc⟩⟩
  let hm : Monotone (fun j : Λ' => j.val) := fun _ _ hab => hab
  let inc : Λ' ⥤ Λ := hm.functor
  letI : inc.Final := hm.final_functor_iff.mpr fun j => by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i₀ j
    exact ⟨⟨k, hik⟩, hjk⟩
  apply IsClassicalAffine.of A (fun j : Λ' => I j.val) (inc ⋙ D) (fun j => e j.val)
  refine ⟨?_, fun hij => h.2.1 hij, ?_, ?_, ?_⟩
  · intro j
    refine ⟨(h.1 j.val).1, (fun V hV => ?_), hJ.2.2.1, hJ.2.2.2⟩
    obtain ⟨n, hn⟩ := hJ.2.1 V hV
    exact ⟨n, Set.Subset.trans (Ideal.pow_right_mono
      (show I j.val ≤ J from (h.2.1 j.property).trans hi₀) n) hn⟩
  · rcases h.2.2.1 with ⟨hΛ, hthick, c, ⟨hc⟩, hX⟩
    exact ⟨⟨⟨i₀, le_rfl⟩⟩, fun f => hthick (inc.map f), c.whisker inc,
      ⟨(Functor.Final.isColimitWhiskerEquiv inc c).symm hc⟩, hX⟩
  · intro i j f hI
    exact h.2.2.2.1 (inc.map f) hI
  · intro V hV
    obtain ⟨j, hj⟩ := h.2.2.2.2 V hV
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i₀ j
    exact ⟨⟨k, hik⟩, Set.Subset.trans (h.2.1 hjk) hj⟩

set_option maxHeartbeats 800000 in
/-- A weakly adic affine formal algebraic space is countably indexed. -/
instance IsCountablyIndexedAffine.of_isWeaklyAdicAffine
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsWeaklyAdicAffine X] : IsCountablyIndexedAffine X := by
  classical
  obtain ⟨A, hA, hTop, hAdic, Λ, hPre, hDir, I, D, e, h⟩ :=
    (inferInstance : IsWeaklyAdicAffine X).exists_weakly_adic_presentation
  letI : CommRing A := hA
  letI : TopologicalSpace A := hTop
  letI : IsWeaklyAdicRing A := hAdic
  letI : Preorder Λ := hPre
  letI : IsDirected Λ (· ≤ ·) := hDir
  let Q := 𝒮.bigAffineToScheme S
  let H := 𝒮.bigAffineInclusion S ⋙
    (𝒮.bigTopology S).sheafifiedRepresentableFunctor
  -- Extend the diagram to all reverse inclusions of its quotient ideals.
  -- This avoids assuming that the original index order has countable cofinality.
  let q {i j : Λ} (hij : I j ≤ I i) : Q.obj (D.obj i) ⟶ Q.obj (D.obj j) :=
    (e i).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hij)) ≫ (e j).inv
  have q_comp {i j k : Λ} (hij : I j ≤ I i) (hjk : I k ≤ I j) :
      q hij ≫ q hjk = q (hjk.trans hij) := by
    have hf : CommRingCat.ofHom (Ideal.Quotient.factor hjk) ≫
        CommRingCat.ofHom (Ideal.Quotient.factor hij) =
        CommRingCat.ofHom (Ideal.Quotient.factor (hjk.trans hij)) :=
      congrArg CommRingCat.ofHom (Ideal.Quotient.factor_comp hjk hij)
    have hs := congrArg Spec.map hf
    rw [Spec.map_comp] at hs
    simpa only [q, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun t => (e i).hom ≫ t ≫ (e k).inv) hs
  have q_old {i j : Λ} (f : i ⟶ j) :
      q (h.2.1 (leOfHom f)) = Q.map (D.map f) := by
    have hw := (h.2.2.2.1 f (h.2.1 (leOfHom f))).w
    simpa only [q, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun t => t ≫ (e j).inv) hw.symm
  let m {i j : Λ} (hij : I j ≤ I i) : D.obj i ⟶ D.obj j :=
    ObjectProperty.homMk (Over.homMk (𝒮.fullyFaithful.preimage
      (X := (D.obj i).obj.left) (Y := (D.obj j).obj.left) (q hij)) (by
      apply 𝒮.fullyFaithful.map_injective
      rw [𝒮.toScheme.map_comp, 𝒮.fullyFaithful.map_preimage]
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      have wi := congrArg 𝒮.toScheme.map (D.map (homOfLE hik)).hom.w
      have wj := congrArg 𝒮.toScheme.map (D.map (homOfLE hjk)).hom.w
      rw [𝒮.toScheme.map_comp] at wi wj
      change Q.map (D.map (homOfLE hik)) ≫
        𝒮.toScheme.map (D.obj k).obj.hom = _ at wi
      change Q.map (D.map (homOfLE hjk)) ≫
        𝒮.toScheme.map (D.obj k).obj.hom = _ at wj
      let t (l : Λ) := 𝒮.toScheme.map (D.obj l).obj.hom
      change q hij ≫ t j = t i
      calc
        q hij ≫ t j = q hij ≫ (Q.map (D.map (homOfLE hjk)) ≫ t k) :=
          congrArg (fun z => q hij ≫ z) wj.symm
        _ = (q hij ≫ Q.map (D.map (homOfLE hjk))) ≫ t k :=
          (Category.assoc _ _ _).symm
        _ = (q hij ≫ q (h.2.1 hjk)) ≫ t k :=
          congrArg (fun z => (q hij ≫ z) ≫ t k) (q_old (homOfLE hjk)).symm
        _ = q (h.2.1 hik) ≫ t k :=
          congrArg (fun z => z ≫ t k) (q_comp hij (h.2.1 hjk))
        _ = t i := (congrArg (fun z => z ≫ t k) (q_old (homOfLE hik))).trans wi))
  have qm {i j : Λ} (hij : I j ≤ I i) : Q.map (m hij) = q hij :=
    𝒮.fullyFaithful.map_preimage _
  have m_ext {i j : Λ} {f g : D.obj i ⟶ D.obj j}
      (hw : Q.map f = Q.map g) : f = g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact 𝒮.fullyFaithful.map_injective hw
  have m_old {i j : Λ} (f : i ⟶ j) :
      m (h.2.1 (leOfHom f)) = D.map f :=
    m_ext ((qm _).trans (q_old f))
  have m_comp {i j k : Λ} (hij : I j ≤ I i) (hjk : I k ≤ I j) :
      m hij ≫ m hjk = m (hjk.trans hij) := by
    apply m_ext
    rw [Q.map_comp, qm, qm, qm, q_comp]
  let K := ULift.{0} Λ
  letI : LE K := ⟨fun i j => I j.down ≤ I i.down⟩
  letI : Preorder K := Preorder.lift (fun i : K => OrderDual.toDual (I i.down))
  letI : Category K := Preorder.smallCategory K
  let E : K ⥤ 𝒮.bigAffineSite S :=
    { obj := fun i => D.obj i.down
      map := fun {i j} f => m (show i ≤ j from leOfHom f)
      map_id := fun i => by
        rw [m_old (𝟙 i.down), D.map_id]
      map_comp := fun {i j k} f g =>
        (m_comp (show i ≤ j from leOfHom f) (show j ≤ k from leOfHom g)).symm }
  rcases h.2.2.1 with ⟨hΛ, hthick, c, ⟨hc⟩, hX⟩
  have mw {i j : Λ} (hij : I j ≤ I i) :
      H.map (m hij) ≫ c.ι.app j = c.ι.app i := by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hm : m hij ≫ D.map (homOfLE hjk) = D.map (homOfLE hik) :=
      (congrArg (fun z => m hij ≫ z) (m_old (homOfLE hjk)).symm).trans
        ((m_comp hij (h.2.1 hjk)).trans (m_old (homOfLE hik)))
    exact (congrArg (fun z => H.map (m hij) ≫ z) (c.w (homOfLE hjk)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z => z ≫ c.ι.app k) (H.map_comp _ _).symm).trans
          ((congrArg (fun z => H.map z ≫ c.ι.app k) hm).trans (c.w (homOfLE hik)))))
  let cE : Cocone (E ⋙ H) :=
    { pt := c.pt
      ι := { app := fun i => c.ι.app i.down
             naturality := fun i j f => by
               change H.map (m (show i ≤ j from leOfHom f)) ≫ c.ι.app j.down =
                 c.ι.app i.down ≫ 𝟙 _
               rw [Category.comp_id]
               exact mw (show i ≤ j from leOfHom f) } }
  let restrict (s : Cocone (E ⋙ H)) : Cocone (D ⋙ H) :=
    { pt := s.pt
      ι := { app := fun i => s.ι.app (ULift.up i)
             naturality := fun i j f => by
               change H.map (D.map f) ≫ s.ι.app (ULift.up j) =
                 s.ι.app (ULift.up i) ≫ 𝟙 _
               rw [Category.comp_id]
               have hw := s.w (homOfLE (show
                 (ULift.up i : K) ≤ ULift.up j from h.2.1 (leOfHom f)))
               change H.map (m (h.2.1 (leOfHom f))) ≫ _ = _ at hw
               rw [m_old f] at hw
               exact hw } }
  have hcE : IsColimit cE :=
    { desc := fun s => hc.desc (restrict s)
      fac := fun s i => hc.fac (restrict s) i.down
      uniq := fun s f hf => hc.uniq (restrict s) f (fun i => hf (ULift.up i)) }
  obtain ⟨J, hJ⟩ := IsWeaklyPreadicRing.exists_ideal_isWeaklyAdic (R := A)
  have hb : ∀ n : ℕ, ∃ i, (I i : Set A) ⊆ ((J ^ n).closure : Set A) := by
    intro n
    exact h.2.2.2.2 _ ((hJ.1 n).mem_nhds (J ^ n).closure.zero_mem)
  choose b hb using hb
  have hu : ∀ i j : Λ, ∃ k, i ≤ k ∧ j ≤ k := fun i j => exists_ge_ge i j
  choose upper hu₁ hu₂ using hu
  let a : ℕ → Λ := fun n => Nat.rec (b 0) (fun n prev => upper prev (b (n + 1))) n
  have ha : Monotone a := monotone_nat_of_le_succ (fun n => hu₁ _ _)
  have hab (n : ℕ) : b n ≤ a n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hu₂ _ _
  have haI (n : ℕ) : (I (a n) : Set A) ⊆ ((J ^ n).closure : Set A) :=
    Set.Subset.trans (h.2.1 (hab n)) (hb n)
  have hn : Monotone (fun n : ℕ => (ULift.up (a n) : K)) :=
    fun i j hij => h.2.1 (ha hij)
  let N := hn.functor
  letI : N.Final := hn.final_functor_iff.mpr fun i => by
    obtain ⟨n, _, hn⟩ := hJ.2.mem_iff.mp ((h.1 i.down).1.mem_nhds (I i.down).zero_mem)
    exact ⟨n, Set.Subset.trans (haI n) hn⟩
  refine
    { toIsAffineFormalAlgebraicSpace :=
        (inferInstance : IsWeaklyAdicAffine X).toIsMcQuillan.toIsAffineFormalAlgebraicSpace
      exists_nat_colimit := ⟨N ⋙ E, ?_⟩ }
  refine ⟨?_, cE.whisker N, ⟨(Functor.Final.isColimitWhiskerEquiv N cE).symm hcE⟩, hX⟩
  intro i j f
  change IsThickening (Q.map (m (h.2.1 (ha (leOfHom f)))))
  rw [m_old (homOfLE (ha (leOfHom f)))]
  exact hthick _

/-- In a sequential affine thickening presentation, every section of a stage
extends to a compatible family. This is the surjectivity of projections of a
sequential inverse system of surjections. -/
theorem IsNatDirectedAffineThickeningColimit.exists_compatible_globalSections
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {D : ℕ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (h : IsNatDirectedAffineThickeningColimit D X)
    (i : ℕ) (x : Γ((𝒮.bigAffineToScheme S).obj (D.obj i), ⊤)) :
    ∃ s : (j : ℕ) → Γ((𝒮.bigAffineToScheme S).obj (D.obj j), ⊤),
      (∀ {j k : ℕ} (f : j ⟶ k),
        ((𝒮.bigAffineToScheme S).map (D.map f)).appTop (s k) = s j) ∧ s i = x := by
  let F : ℕᵒᵖ ⥤ Type u :=
    D.op ⋙ (𝒮.bigAffineToScheme S).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  have hsurj {j k : ℕ} (hjk : j ≤ k) :
      Function.Surjective (F.map (homOfLE hjk).op) := by
    letI : IsAffine ((𝒮.bigAffineToScheme S).obj (D.obj k)) := (D.obj k).property
    letI := h.1 (homOfLE hjk)
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine
      ((𝒮.bigAffineToScheme S).map (D.map (homOfLE hjk)))).2
  let M : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => max i n) from
    fun _ _ hab => max_le_max_left i hab).functor
  let G := M.op ⋙ F
  obtain ⟨x0, hx0⟩ := hsurj (le_max_left i 0) x
  obtain ⟨y, hy⟩ := Types.surjective_π_app_zero_of_surjective_map_aux
    (F := G) (fun n => hsurj (max_le_max_left i (Nat.le_succ n)))
    (show G.obj (Opposite.op 0) from x0)
  change y.val (Opposite.op 0) = x0 at hy
  have hmap {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
      (z : F.obj (Opposite.op c)) :
      F.map (homOfLE hab).op (F.map (homOfLE hbc).op z) =
        F.map (homOfLE (hab.trans hbc)).op z := by
    change (F.map (homOfLE hbc).op ≫ F.map (homOfLE hab).op) z = _
    rw [← F.map_comp]
    rfl
  refine ⟨fun n => F.map (homOfLE (le_max_right i n)).op (y.val (Opposite.op n)), ?_, ?_⟩
  · intro j k f
    change F.map (homOfLE (leOfHom f)).op
      (F.map (homOfLE (le_max_right i k)).op (y.val (Opposite.op k))) =
        F.map (homOfLE (le_max_right i j)).op (y.val (Opposite.op j))
    have hyjk := y.property ((homOfLE (leOfHom f)).op)
    change F.map (homOfLE (max_le_max_left i (leOfHom f))).op
      (y.val (Opposite.op k)) = y.val (Opposite.op j) at hyjk
    rw [← hyjk, hmap, hmap]
  · have hy0i := y.property ((homOfLE (Nat.zero_le i)).op)
    change F.map (homOfLE (show max i 0 ≤ max i i from max_le_max_left i (Nat.zero_le i))).op
      (y.val (Opposite.op i)) = y.val (Opposite.op 0) at hy0i
    change F.map (homOfLE (le_max_right i i)).op (y.val (Opposite.op i)) = x
    rw [← hmap (le_max_left i 0) (max_le_max_left i (Nat.zero_le i)), hy0i, hy]
    exact hx0

/-- A countably indexed affine formal algebraic space is McQuillan. -/
instance IsMcQuillan.of_isCountablyIndexedAffine {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsCountablyIndexedAffine X] : IsMcQuillan X := by
  obtain ⟨D, h⟩ := IsCountablyIndexedAffine.spec X
  letI : Preorder (CategoryTheory.AsSmall.{max u v} ℕ) :=
    Preorder.lift (fun n : CategoryTheory.AsSmall.{max u v} ℕ => ULift.down n)
  letI : Category (CategoryTheory.AsSmall.{max u v} ℕ) := Preorder.smallCategory _
  let downF : CategoryTheory.AsSmall.{max u v} ℕ ⥤ ℕ :=
    { obj := fun n => ULift.down n
      map := fun {i j} f => homOfLE (by
        change ULift.down i ≤ ULift.down j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let upF : ℕ ⥤ CategoryTheory.AsSmall.{max u v} ℕ :=
    { obj := fun n => ULift.up n
      map := fun {i j} f => homOfLE (by
        change ULift.up i ≤ ULift.up j
        exact f.down.down)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let eSmall : CategoryTheory.AsSmall.{max u v} ℕ ≌ ℕ :=
    { functor := downF
      inverse := upF
      unitIso := NatIso.ofComponents (fun n => eqToIso (ULift.ext _ _ rfl))
      counitIso := NatIso.ofComponents (fun n => Iso.refl n) }
  letI : IsDirected (CategoryTheory.AsSmall.{max u v} ℕ) (· ≤ ·) :=
    ⟨fun a b => ⟨ULift.up (max (ULift.down a) (ULift.down b)),
      by exact le_max_left (ULift.down a) (ULift.down b),
      by exact le_max_right (ULift.down a) (ULift.down b)⟩⟩
  let D' := downF ⋙ D
  have hcolim : IsDirectedAffineThickeningColimit D' X := by
    rcases h with ⟨hthick, c, ⟨hc⟩, hX⟩
    exact ⟨⟨ULift.up 0⟩, fun f => hthick (downF.map f),
      c.whisker downF, ⟨hc.whiskerEquivalence eSmall⟩, hX⟩
  refine { exists_surjective_limit_colimit :=
    ⟨_, inferInstance, inferInstance, D', hcolim, ?_⟩ }
  intro i x
  obtain ⟨s, hs, hx⟩ := h.exists_compatible_globalSections (ULift.down i) x
  exact ⟨fun j => s (ULift.down j), fun f => hs (downF.map f), hx⟩

end AlgebraicGeometry
