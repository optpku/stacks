module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.BoundedSubcomplex
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts

@[expose] public section

/-!
# Countable replacement of right roofs

Only the source of the roof must satisfy the strict Brown bound. The auxiliary
complex is arbitrary. We first lift all source cohomology through the denominator,
then repeatedly fill the relative boundaries using the one-step construction.
The cardinal bounds are proved below; the filtered-homology argument remains a named
proof obligation.
-/

open CategoryTheory Limits
open CategoryTheory.GrothendieckBoundedSubcomplex

set_option backward.isDefEq.respectTransparency false

universe w v u d

namespace CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckFactorization

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
variable {G : C} (hG : IsSeparator G)
variable {K Z L : CochainComplex C ℤ} (s : Z ⟶ K) [QuasiIso s]

/-- The actual epimorphism to source cohomology used to choose the seed. -/
noncomputable def seedProjection (i : ℤ) : Z.cycles i ⟶ K.homology i :=
  Z.homologyπ i ≫ HomologicalComplex.homologyMap s i

/-- Its epimorphy follows from the given denominator, with no acyclicity assumption. -/
theorem seedProjection_epi (i : ℤ) : Epi (seedProjection s i) := by
  dsimp only [seedProjection]
  infer_instance

/-- Existing separator refinement, whose choices satisfy the proved detecting property. -/
noncomputable def roofSeedFamily (i : ℤ) : SeparatorEpi.Family.{w} G (seedProjection s i) := by
  haveI := seedProjection_epi s i
  exact SeparatorEpi.Family.ofSeparator hG _

/-- A graded seed in the arbitrary roof vertex covering every source cohomology group. -/
noncomputable def roofSeed (i : ℤ) : Subobject (Z.X i) :=
  imageSubobject ((roofSeedFamily hG s i).refinement.arrow ≫ Z.iCycles i)

/-- Relative boundaries of a stage, pulled back from the ambient differential.
We use the canonical image epimorphism, so ambient acyclicity is unnecessary. -/
noncomputable abbrev boundaryProjection (T : HomologicalComplex.TermwiseSubcomplex Z) (i : ℤ) :=
  factorThruImageSubobject (pullback.snd (Z.d i (i + 1)) (T.X (i + 1)).arrow)

/-- Small preimages of precisely those relative boundaries, using the existing proved
separator refinement. Taking the image also avoids any dependence on a chosen representative. -/
noncomputable def boundaryPreimage (T : HomologicalComplex.TermwiseSubcomplex Z) (i : ℤ) :
    Subobject (Z.X i) :=
  imageSubobject ((SeparatorEpi.Family.ofSeparator hG (boundaryProjection T i)).refinement.arrow ≫
    pullback.fst (Z.d i (i + 1)) (T.X (i + 1)).arrow)

/-- The relative extension step adjoins the small preimages and closes under the
ambient differential. This is the image formulation of the predecessor's relative completion;
it uses only the neutral refinement API, so the interface is independently buildable. -/
noncomputable def roofExtension (T : HomologicalComplex.TermwiseSubcomplex Z) :
    HomologicalComplex.TermwiseSubcomplex Z :=
  differentialClosure (fun i ↦ T.X i ⊔ boundaryPreimage hG T i)

/-- The transition inequality for the specified relative extension. -/
theorem le_roofExtension (T : HomologicalComplex.TermwiseSubcomplex Z) (i : ℤ) :
    T.X i ≤ (roofExtension hG T).X i := by
  change T.X i ≤ differentialClosureX (fun j ↦ T.X j ⊔ boundaryPreimage hG T j) i
  exact (show T.X i ≤ T.X i ⊔ boundaryPreimage hG T i from le_sup_left).trans
    (le_differentialClosureX (fun j ↦ T.X j ⊔ boundaryPreimage hG T j) i)

/-- The explicit countable relative-completion tower. -/
noncomputable def roofTower : ℕ → HomologicalComplex.TermwiseSubcomplex Z :=
  extensionTower (roofExtension hG) (differentialClosure (roofSeed hG s))

/-- The transition morphisms are the componentwise subobject inclusions. -/
noncomputable def roofTowerMap (n : ℕ) :
    (roofTower hG s n).complex ⟶ (roofTower hG s (n + 1)).complex :=
  extensionTowerMap (roofExtension hG) (le_roofExtension hG) _ n

/-- The final roof vertex, constructed without selecting a complex from an existence proof. -/
noncomputable def roofSubcomplex : HomologicalComplex.TermwiseSubcomplex Z :=
  countableClosure (roofTower hG s)

/-- The canonical morphism from any finite stage to the final vertex. -/
noncomputable def roofTowerToVertex (n : ℕ) :
    (roofTower hG s n).complex ⟶ (roofSubcomplex hG s).complex :=
  toCountableClosure (roofTower hG s) n

/-- Size decreases along the canonical epimorphisms used below. -/
theorem smallCardinal_le_of_epi {A B : C} (f : A ⟶ B) [Epi f] :
    Subobject.smallCardinal.{w} B ≤ Subobject.smallCardinal.{w} A := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (Subobject.cardinalMk_le_of_epi f)

/-- The proved separator presentation controls the actual refinement used by the tower. -/
theorem refinement_smallCardinal_le {A B : C} (p : A ⟶ B) [Epi p] :
    Subobject.smallCardinal.{w}
      ((SeparatorEpi.Family.ofSeparator hG p).refinement : C) ≤
        Subobject.smallCoproductCardinal G (Subobject.smallCardinal.{w} B) := by
  have h := (SeparatorEpi.Family.ofSeparator hG p).cardinalMk_refinement_le
  rw [SeparatorEpi.familyBound,
    Subobject.cardinalMk_coprod_const_eq_coproductCardinal G
      (Subobject.smallCardinal.{w} B) rfl] at h
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Subobject.smallCoproductCardinal,
    Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr h

/-- Source cohomology is a quotient of a subobject of the source term. -/
theorem homology_smallCardinal_le (i : ℤ) :
    Subobject.smallCardinal.{w} (K.homology i) ≤ Subobject.smallCardinal.{w} (K.X i) :=
  (smallCardinal_le_of_epi (K.homologyπ i)).trans
    (Subobject.smallCardinal_le_of_mono (K.iCycles i))

/-- The seed bound pays only for source cohomology, not for the arbitrary vertex. -/
theorem roofSeed_cardinal_lt
    (hK : ∀ i, Subobject.smallCardinal.{w} (K.X i) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} (roofSeed hG s i : C) < brownBound G := by
  haveI := seedProjection_epi s i
  exact (seed_cardinal_le _).trans_lt
    ((refinement_smallCardinal_le hG (seedProjection s i)).trans_lt
      (growth_lt_brownBound G ((homology_smallCardinal_le (K := K) i).trans_lt (hK i))))

/-- Relative boundaries are subquotients of the next small term. -/
theorem boundaryPreimage_cardinal_lt (T : HomologicalComplex.TermwiseSubcomplex Z)
    (hT : ∀ i, Subobject.smallCardinal.{w} (T.complex.X i) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} (boundaryPreimage hG T i : C) < brownBound G := by
  exact (seed_cardinal_le _).trans_lt
    ((refinement_smallCardinal_le hG (boundaryProjection T i)).trans_lt
      (growth_lt_brownBound G
        ((Subobject.smallCardinal_le_of_mono
          (imageSubobject (pullback.snd (Z.d i (i + 1)) (T.X (i + 1)).arrow)).arrow).trans_lt
          (hT (i + 1)))))

/-- Binary sums below the predecessor's strict cutoff remain below it. -/
theorem add_lt_brownBound (G : C) {κ μ : Cardinal.{w}}
    (hκ : κ < brownBound G) (hμ : μ < brownBound G) : κ + μ < brownBound G := by
  let a : ℕ → Cardinal.{w} := fun n ↦ if n = 0 then κ else μ
  have ha : ∀ n, a n < brownBound G := fun n ↦ by
    dsimp [a]
    split_ifs <;> assumption
  have h : κ + μ ≤ Cardinal.sum a := by
    rw [Cardinal.sum_nat_eq_add_sum_succ]
    exact add_le_add le_rfl (Cardinal.le_sum (fun n ↦ a (n + 1)) 0)
  exact h.trans_lt (sum_lt_brownBound G a ha)

/-- Differential closure preserves the predecessor's strict cutoff. -/
theorem differentialClosure_cardinal_lt (hG : IsSeparator G) {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i))
    (hS : ∀ i, Subobject.smallCardinal.{w} (S i : C) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} ((differentialClosure S).complex.X i) < brownBound G := by
  exact (differentialClosure_cardinal_le hG S
    (fun j ↦ Subobject.smallCardinal.{w} (S j : C)) (fun _ ↦ le_rfl) i).trans_lt
      (growth_lt_brownBound G (add_lt_brownBound G (hS i) (hS (i - 1))))

/-- One relative extension preserves strict smallness in every degree. -/
theorem roofExtension_cardinal_lt (T : HomologicalComplex.TermwiseSubcomplex Z)
    (hT : ∀ i, Subobject.smallCardinal.{w} (T.complex.X i) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} ((roofExtension hG T).complex.X i) < brownBound G := by
  apply differentialClosure_cardinal_lt hG
  intro j
  exact (smallCardinal_sup_le hG _ _).trans_lt
    (growth_lt_brownBound G
      (add_lt_brownBound G (hT j) (boundaryPreimage_cardinal_lt hG T hT j)))

/-- Finite stages are small because seed cohomology is a subquotient of the small source
terms; each completion uses only finitely many growth and sum operations. -/
theorem roofTower_cardinal_lt
    (hK : ∀ i, Subobject.smallCardinal.{w} (K.X i) < brownBound G) (n : ℕ) (i : ℤ) :
    Subobject.smallCardinal.{w} ((roofTower hG s n).complex.X i) < brownBound G := by
  induction n generalizing i with
  | zero => exact differentialClosure_cardinal_lt hG _ (roofSeed_cardinal_lt hG s hK) i
  | succ n ih => exact roofExtension_cardinal_lt hG _ ih i

/-- The countable final vertex stays strictly below the very same cutoff. -/
theorem roofSubcomplex_cardinal_lt
    (hK : ∀ i, Subobject.smallCardinal.{w} (K.X i) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} ((roofSubcomplex hG s).complex.X i) < brownBound G :=
  countableClosure_cardinal_lt hG _ (roofTower_cardinal_lt hG s hK) i

/-- Relative completion kills precisely ambient-null classes; exact filtered colimits
and the initial cohomology-covering seed make the final inclusion a quasi-isomorphism.
This statement needs no bound on either complex. -/
theorem roofSubcomplex_quasiIso : QuasiIso (roofSubcomplex hG s).inclusion := by
  sorry

/-- The new denominator is the restriction of the original denominator. -/
noncomputable def roofDenominator : (roofSubcomplex hG s).complex ⟶ K :=
  (roofSubcomplex hG s).inclusion ≫ s

/-- The new numerator is the restriction of the given numerator. -/
noncomputable def roofNumerator (f : Z ⟶ L) : (roofSubcomplex hG s).complex ⟶ L :=
  (roofSubcomplex hG s).inclusion ≫ f

/-- Invertibility is attached to the specified denominator, never supplied as arbitrary data. -/
theorem roofDenominator_quasiIso : QuasiIso (roofDenominator hG s) := by
  haveI := roofSubcomplex_quasiIso hG s
  exact inferInstanceAs (QuasiIso ((roofSubcomplex hG s).inclusion ≫ s))

section ComponentImages

variable (V : CochainComplex C ℤ) (Y : ℕ → CochainComplex C ℤ) (f : V ⟶ ∐ Y)

/-- The component image is taken in the abelian category of complexes. -/
noncomputable def componentImage (n : ℕ) : CochainComplex C ℤ :=
  image (f ≫ Sigma.π Y n)

/-- The specified image inclusions, not a chosen family of derived maps. -/
noncomputable def componentImageInclusion (n : ℕ) : componentImage V Y f n ⟶ Y n :=
  image.ι (f ≫ Sigma.π Y n)

/-- Each image term is an epimorphic image of the corresponding source term. -/
theorem componentImage_cardinal_lt
    (hV : ∀ i, Subobject.smallCardinal.{w} (V.X i) < brownBound G) (n : ℕ) (i : ℤ) :
    Subobject.smallCardinal.{w} ((componentImage V Y f n).X i) < brownBound G := by
  exact (smallCardinal_le_of_epi ((factorThruImage (f ≫ Sigma.π Y n)).f i)).trans_lt
    (hV i)

/-- The image inclusions kill the cokernel component by component. -/
theorem componentImage_cokernel_comp_zero (n : ℕ) :
    f ≫ Sigma.π Y n ≫ Sigma.ι Y n ≫
      cokernel.π (Limits.Sigma.map (componentImageInclusion V Y f)) = 0 := by
  have hz : componentImageInclusion V Y f n ≫ Sigma.ι Y n ≫
      cokernel.π (Limits.Sigma.map (componentImageInclusion V Y f)) = 0 := by
    rw [← Sigma.ι_map_assoc]
    simp
  have h := congrArg (fun z ↦ factorThruImage (f ≫ Sigma.π Y n) ≫ z) hz
  simpa [componentImageInclusion, ← Category.assoc] using h

set_option backward.defeqAttrib.useBackward true in
attribute [local instance] IsFiltered.isConnected in
/-- AB5 reduces vanishing to the finite subcoproducts of the target.
Only these local tests use finite sums; the original map has arbitrary support. -/
theorem componentImage_cokernel_zero :
    f ≫ cokernel.π (Limits.Sigma.map (componentImageInclusion V Y f)) = 0 := by
  classical
  letI : HasCoproducts.{0} C := hasCoproducts_shrink.{0, w} (C := C)
  letI : HasFilteredColimitsOfSize.{0, 0} C := hasFilteredColimitsOfSize_shrink
  letI : AB5OfSize.{0, 0} C := AB5OfSize_shrink.{0, 0, w, w} C
  refine (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone Y).pullback_zero_ext
    (fun S ↦ ?_)
  dsimp only [CoproductsFromFiniteFiltered.liftToFinsetObj_obj,
    Discrete.functor_obj_eq_as, CoproductsFromFiniteFiltered.finiteSubcoproductsCocone_pt,
    Functor.const_obj_obj]
  rw [← pullback.condition_assoc]
  conv_lhs =>
    rhs
    lhs
    rw [CoproductsFromFiniteFiltered.finiteSubcoproductsCocone_ι_app_eq_sum]
  rw [Preadditive.comp_sum_assoc, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro n hn
  have he : pullback.fst
      ((CoproductsFromFiniteFiltered.finiteSubcoproductsCocone Y).ι.app S) f ≫
        Sigma.π (fun a : S ↦ Y a.1.as) n =
      pullback.snd ((CoproductsFromFiniteFiltered.finiteSubcoproductsCocone Y).ι.app S) f ≫
        f ≫ Sigma.π Y n.1.as := by
    rw [← pullback.condition_assoc]
    congr 1
    apply Sigma.hom_ext
    intro j
    by_cases h : j = n
    · subst j
      simp [CoproductsFromFiniteFiltered.finiteSubcoproductsCocone,
        CoproductsFromFiniteFiltered.liftToFinsetObj]
    · have h' : j.1.as ≠ n.1.as := fun he ↦ h (Subtype.ext (Discrete.ext he))
      simp [CoproductsFromFiniteFiltered.finiteSubcoproductsCocone,
        CoproductsFromFiniteFiltered.liftToFinsetObj, Sigma.π, h, h']
  rw [← Category.assoc, he]
  simp only [Category.assoc, componentImage_cokernel_comp_zero, comp_zero]

/-- The canonical pullback projection expresses simultaneous image factorization.
AB5 supplies the simultaneous lift, without a compactness assumption. -/
theorem componentImageComparison_isIso :
    IsIso (pullback.fst f (Limits.Sigma.map (componentImageInclusion V Y f))) := by
  letI : HasCoproducts.{0} C := hasCoproducts_shrink.{0, w} (C := C)
  letI : AB4OfSize.{0} C := AB4OfSize_shrink.{0, w} C
  let m := Limits.Sigma.map (componentImageInclusion V Y f)
  letI : ∀ n, Mono (componentImageInclusion V Y f n) := fun n ↦ by
    dsimp [componentImageInclusion]; infer_instance
  haveI : Mono m := by dsimp [m]; infer_instance
  let l := Abelian.monoLift m f (componentImage_cokernel_zero V Y f)
  let r : V ⟶ pullback f m := pullback.lift (𝟙 V) l (by
    simp [l])
  change IsIso (pullback.fst f m)
  refine ⟨⟨r, ?_, ?_⟩⟩
  · apply (cancel_mono (pullback.fst f m)).mp
    simp [r]
  · simp [r]

/-- The lift uses only the unique inverse of the specified pullback projection. -/
noncomputable def toComponentImages : V ⟶ ∐ (componentImage V Y f) := by
  haveI := componentImageComparison_isIso V Y f
  exact inv (pullback.fst f (Limits.Sigma.map (componentImageInclusion V Y f))) ≫
    pullback.snd f (Limits.Sigma.map (componentImageInclusion V Y f))

/-- The simultaneous lift has the required value in the original direct sum. -/
theorem toComponentImages_fac :
    toComponentImages V Y f ≫ Limits.Sigma.map (componentImageInclusion V Y f) = f := by
  haveI := componentImageComparison_isIso V Y f
  dsimp only [toComponentImages]
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

end ComponentImages

variable [HasDerivedCategory.{d} C]

/-- Value of the constructed roof. The only new inverse is the unique inverse of the
specified localized denominator (the named quasi-isomorphism obligation above). -/
noncomputable def roofValue (f : Z ⟶ L) : _root_.DerivedCategory.Q.obj K ⟶ _root_.DerivedCategory.Q.obj L := by
  haveI := roofDenominator_quasiIso hG s
  exact inv (_root_.DerivedCategory.Q.map (roofDenominator hG s)) ≫ _root_.DerivedCategory.Q.map (roofNumerator hG s f)

/-- Restricting both arrows along the constructed quasi-isomorphism preserves the fraction. -/
theorem roofValue_eq (f : Z ⟶ L) :
    roofValue hG s f = inv (_root_.DerivedCategory.Q.map s) ≫ _root_.DerivedCategory.Q.map f := by
  haveI := roofSubcomplex_quasiIso hG s
  simp [roofValue, roofDenominator, roofNumerator, Functor.map_comp,
    IsIso.inv_comp, Category.assoc]

/-- Any derived morphism from a strictly bounded source has a strictly bounded right roof.
The existential fraction is eliminated only in this Prop proof, never used to select data. -/
theorem exists_bounded_right_roof (hG : IsSeparator G)
    (hK : ∀ i, Subobject.smallCardinal.{w} (K.X i) < brownBound G)
    (φ : _root_.DerivedCategory.Q.obj K ⟶ _root_.DerivedCategory.Q.obj L) :
    ∃ (V : CochainComplex C ℤ) (a : V ⟶ K) (b : V ⟶ L) (ha : QuasiIso a),
      (∀ i, Subobject.smallCardinal.{w} (V.X i) < brownBound G) ∧
      (letI := ha; φ = inv (_root_.DerivedCategory.Q.map a) ≫ _root_.DerivedCategory.Q.map b) := by
  obtain ⟨Z, s, hs, f, hf⟩ := _root_.DerivedCategory.right_fac φ
  haveI := hs
  haveI : QuasiIso s := (_root_.DerivedCategory.isIso_Q_map_iff_quasiIso C s).mp hs
  refine ⟨(roofSubcomplex hG s).complex, roofDenominator hG s,
    roofNumerator hG s f, roofDenominator_quasiIso hG s,
    roofSubcomplex_cardinal_lt hG s hK, ?_⟩
  exact hf.trans (roofValue_eq hG s f).symm

end CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckFactorization
