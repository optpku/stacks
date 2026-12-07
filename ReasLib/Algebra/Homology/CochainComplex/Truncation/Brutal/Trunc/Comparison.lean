module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of brutal truncation tower presentations

The filtration-stage and `stupidTrunc` presentations of the brutal tower are
canonically isomorphic.  This leaf owns the naturality and functor-level
comparison API, together with the compatibility of the two canonical maps to
the source complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

namespace truncIso

/-- The comparison preserves the canonical inclusion at every integer cutoff. -/
@[reassoc]
theorem hom_comp_ι (K : CochainComplex A ℤ) (p : ℤ) :
    (truncIso K p).hom ≫ Trunc.Cutoff.ι K p = ι K p := by
  ext i
  by_cases hi : p ≤ i
  · change (StupidFiltration.stageIso K p).hom.f i ≫ _ = _
    simp only [StupidFiltration.stageIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      dif_pos hi, Iso.trans_hom, Iso.symm_hom, Trunc.Cutoff.ι_f_of_le K p i hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact StupidFiltration.stageActiveIso_hom K p i hi
  · exact (StupidFiltration.termIsZero_of_lt K p i (lt_of_not_ge hi)).eq_of_src _ _

/-- The arbitrary-cutoff brutal comparison is natural in a cochain-complex map. -/
@[reassoc, stacks 0D8Z "naturality of the arbitrary brutal truncation comparison"]
theorem naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    map f p ≫ (truncIso L p).hom =
      (truncIso K p).hom ≫
        HomologicalComplex.stupidTruncMap f (embeddingUpIntGE p) := by
  have hmap : map f p ≫ ι L p = ι K p ≫ f :=
    FilteredComplex.stageMap_comp_stageInclusion (Stupid.map f) p
  ext i
  by_cases hi : p ≤ i
  · haveI : IsIso ((Trunc.Cutoff.ι L p).f i) := by
      rw [Trunc.Cutoff.ι_f_of_le L p i hi]
      infer_instance
    apply (cancel_mono ((Trunc.Cutoff.ι L p).f i)).1
    simpa only [HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun g ↦ g.f i) (show
        (map f p ≫ (truncIso L p).hom) ≫ Trunc.Cutoff.ι L p =
          ((truncIso K p).hom ≫ HomologicalComplex.stupidTruncMap f
            (embeddingUpIntGE p)) ≫ Trunc.Cutoff.ι L p by
        rw [Category.assoc, hom_comp_ι, hmap, Category.assoc,
          ← Trunc.Cutoff.map, Trunc.Cutoff.map_comp_ι, ← Category.assoc, hom_comp_ι])
  · exact (StupidFiltration.termIsZero_of_lt K p i (lt_of_not_ge hi)).eq_of_src _ _

/-- The inverse arbitrary-cutoff brutal comparison satisfies the reverse naturality square. -/
@[reassoc, stacks 0D8Z "inverse naturality of the arbitrary brutal truncation comparison"]
theorem inv_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    HomologicalComplex.stupidTruncMap f (embeddingUpIntGE p) ≫ (truncIso L p).inv =
      (truncIso K p).inv ≫ map f p := by
  apply (cancel_epi (truncIso K p).hom).1
  rw [← Category.assoc, ← naturality]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end truncIso

end Stage

namespace Tower

namespace truncIso

/-- The stage comparison is natural in a cochain-complex map. -/
@[reassoc, stacks 0D8Z "naturality of the brutal stage comparison"]
theorem naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    mapApp f n ≫ (truncIso L n).hom =
      (truncIso K n).hom ≫ Trunc.mapApp f n := by
  exact Stage.truncIso.naturality f (index n)

/-- The inverse brutal stage comparison satisfies the reverse naturality square. -/
@[reassoc, stacks 0D8Z "inverse naturality of the brutal stage comparison"]
theorem inv_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    Trunc.mapApp f n ≫ (truncIso L n).inv =
      (truncIso K n).inv ≫ mapApp f n := by
  exact Stage.truncIso.inv_naturality f (index n)

/-- The stage comparison intertwines every morphism in the two brutal tower diagrams. -/
@[reassoc, stacks 0D8Z "diagram naturality of the brutal stage comparison"]
theorem diagram_naturality (K : CochainComplex A ℤ)
    {m n : ℕ} (f : m ⟶ n) :
    (diagram K).map f ≫ (truncIso K n).hom =
      (truncIso K m).hom ≫ (Trunc.diagram K).map f := by
  have hleft : (diagram K).map f ≫ ι K n = ι K m := by
    have h := (toConst K).naturality f
    change (diagram K).map f ≫ ι K n = ι K m ≫ 𝟙 K at h
    simpa only [Category.comp_id] using h
  have hright : (Trunc.diagram K).map f ≫ Trunc.ι K n = Trunc.ι K m := by
    have h := (Trunc.toConst K).naturality f
    change (Trunc.diagram K).map f ≫ Trunc.ι K n = Trunc.ι K m ≫ 𝟙 K at h
    simpa only [Category.comp_id] using h
  have hhom (k : ℕ) : (truncIso K k).hom ≫ Trunc.ι K k = ι K k :=
    Stage.truncIso.hom_comp_ι K (index k)
  ext i
  by_cases hi : index m ≤ i
  · have hi' : index n ≤ i := (FilteredComplex.NegStage.index_anti (leOfHom f)).trans hi
    haveI : IsIso ((Trunc.ι K n).f i) := Trunc.ι_f_isIso K n i hi'
    apply (cancel_mono ((Trunc.ι K n).f i)).1
    exact congrArg (fun g ↦ g.f i) (show
        ((diagram K).map f ≫ (truncIso K n).hom) ≫ Trunc.ι K n =
          ((truncIso K m).hom ≫ (Trunc.diagram K).map f) ≫ Trunc.ι K n by
        erw [Category.assoc, hhom, hleft, Category.assoc, hright, hhom])
  · exact (StupidFiltration.termIsZero_of_lt K (index m) i (lt_of_not_ge hi)).eq_of_src _ _

/-- The inverse stage comparisons intertwine every morphism in the two brutal tower diagrams. -/
@[reassoc, stacks 0D8Z "inverse diagram naturality of the brutal stage comparison"]
theorem diagram_inv_naturality (K : CochainComplex A ℤ)
    {m n : ℕ} (f : m ⟶ n) :
    (Trunc.diagram K).map f ≫ (truncIso K n).inv =
      (truncIso K m).inv ≫ (diagram K).map f := by
  apply (cancel_epi (truncIso K m).hom).1
  erw [← Category.assoc, ← diagram_naturality]
  erw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end truncIso

/-- The two models of the brutal tower form canonically isomorphic diagrams. -/
@[stacks 0D8Z "comparison of filtration-stage and stupid-truncation brutal diagrams"]
noncomputable def diagramIso (K : CochainComplex A ℤ) :
    diagram K ≅ Trunc.diagram K :=
  NatIso.ofComponents (fun n ↦ truncIso K n)
    (fun {_ _} f ↦ truncIso.diagram_naturality K f)

namespace diagramIso

/-- A component of `diagramIso` is the canonical stage comparison. -/
@[simp, stacks 0D8Z "component of the brutal diagram comparison"]
theorem app (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).app n = truncIso K n := rfl

/-- The forward component of `diagramIso` is the forward stage comparison. -/
@[simp, stacks 0D8Z "forward component of the brutal diagram comparison"]
theorem hom_app (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).hom.app n = (truncIso K n).hom := rfl

/-- The inverse component of `diagramIso` is the inverse stage comparison. -/
@[simp, stacks 0D8Z "inverse component of the brutal diagram comparison"]
theorem inv_app (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).inv.app n = (truncIso K n).inv := rfl

/-- The diagram comparison is natural in the cochain complex. -/
@[reassoc, stacks 0D8Z "naturality of the brutal diagram comparison"]
theorem naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    map f ≫ (diagramIso L).hom =
      (diagramIso K).hom ≫ Trunc.map f := by
  apply NatTrans.ext
  funext n
  exact truncIso.naturality f n

/-- The inverse diagram comparison is natural in the cochain complex. -/
@[reassoc, stacks 0D8Z "inverse naturality of the brutal diagram comparison"]
theorem inv_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    Trunc.map f ≫ (diagramIso L).inv =
      (diagramIso K).inv ≫ map f := by
  apply NatTrans.ext
  funext n
  exact truncIso.inv_naturality f n

/-- The forward diagram comparison commutes with the canonical maps to the source complex. -/
@[reassoc, stacks 0D8Z "brutal diagram comparison and source transformation"]
theorem hom_comp_toConst (K : CochainComplex A ℤ) :
    (diagramIso K).hom ≫ Trunc.toConst K = toConst K := by
  apply NatTrans.ext
  funext n
  exact Stage.truncIso.hom_comp_ι K (index n)

/-- The inverse diagram comparison commutes with the canonical maps to the source complex. -/
@[reassoc, stacks 0D8Z "inverse brutal diagram comparison and source transformation"]
theorem inv_comp_toConst (K : CochainComplex A ℤ) :
    (diagramIso K).inv ≫ toConst K = Trunc.toConst K := by
  apply (cancel_epi (diagramIso K).hom).1
  rw [Iso.hom_inv_id_assoc, hom_comp_toConst]

/-- At each tower index, the diagram comparison identifies the two cocone legs. -/
@[simp, reassoc, stacks 0D8Z "brutal diagram comparison on cocone legs"]
theorem hom_app_comp_cocone_ι_app (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).hom.app n ≫ (Trunc.cocone K).ι.app n =
      (cocone K).ι.app n := by
  exact Stage.truncIso.hom_comp_ι K (index n)

/-- At each tower index, the forward diagram comparison identifies the two stage inclusions into
the source complex. -/
@[reassoc, stacks 0D8Z "brutal diagram comparison on stage inclusions"]
theorem hom_app_comp_ι (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).hom.app n ≫ Trunc.ι K n = ι K n := by
  exact Stage.truncIso.hom_comp_ι K (index n)

/-- At each tower index, the inverse diagram comparison identifies the two stage inclusions into
the source complex. -/
@[reassoc, stacks 0D8Z "inverse brutal diagram comparison on stage inclusions"]
theorem inv_app_comp_ι (K : CochainComplex A ℤ) (n : ℕ) :
    (diagramIso K).inv.app n ≫ ι K n = Trunc.ι K n := by
  apply (cancel_epi (truncIso K n).hom).1
  change (truncIso K n).hom ≫ ((truncIso K n).inv ≫ ι K n) =
    (truncIso K n).hom ≫ Trunc.ι K n
  rw [Iso.hom_inv_id_assoc]
  exact (Stage.truncIso.hom_comp_ι K (index n)).symm

end diagramIso

/-- The transported brutal tower functor is naturally isomorphic to the stupid-truncation tower
functor. -/
@[stacks 0D8Z "functor-level comparison of brutal tower presentations"]
noncomputable def functorIso :
    functor (A := A) ≅ Trunc.functor (A := A) :=
  NatIso.ofComponents (fun K ↦ diagramIso K)
    (fun {_ _} f ↦ diagramIso.naturality f)

namespace functorIso

/-- The forward functor comparison satisfies its naturality square. -/
@[reassoc, stacks 0D8Z "forward naturality of the brutal tower functor comparison"]
theorem hom_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (functor (A := A)).map f ≫ (functorIso (A := A)).hom.app L =
      (functorIso (A := A)).hom.app K ≫ (Trunc.functor (A := A)).map f := by
  exact (functorIso (A := A)).hom.naturality f

/-- The inverse functor comparison satisfies the reverse naturality square. -/
@[reassoc, stacks 0D8Z "inverse naturality of the brutal tower functor comparison"]
theorem inv_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (Trunc.functor (A := A)).map f ≫ (functorIso (A := A)).inv.app L =
      (functorIso (A := A)).inv.app K ≫ (functor (A := A)).map f := by
  exact (functorIso (A := A)).inv.naturality f

/-- A component of `functorIso` is the comparison of the corresponding tower diagrams. -/
@[simp, stacks 0D8Z "component of the brutal tower functor comparison"]
theorem app (K : CochainComplex A ℤ) :
    (functorIso (A := A)).app K = diagramIso K := rfl

/-- The forward component of `functorIso` is the forward diagram comparison. -/
@[simp, stacks 0D8Z "forward component of the brutal tower functor comparison"]
theorem hom_app (K : CochainComplex A ℤ) :
    (functorIso (A := A)).hom.app K = (diagramIso K).hom := rfl

/-- Evaluating the forward functor comparison at a tower index gives the forward stage
comparison. -/
@[simp, stacks 0D8Z "indexed forward component of the brutal tower functor comparison"]
theorem hom_app_app (K : CochainComplex A ℤ) (n : ℕ) :
    ((functorIso (A := A)).hom.app K).app n = (truncIso K n).hom := rfl

/-- The inverse component of `functorIso` is the inverse diagram comparison. -/
@[simp, stacks 0D8Z "inverse component of the brutal tower functor comparison"]
theorem inv_app (K : CochainComplex A ℤ) :
    (functorIso (A := A)).inv.app K = (diagramIso K).inv := rfl

/-- Evaluating the inverse functor comparison at a tower index gives the inverse stage comparison.
-/
@[simp, stacks 0D8Z "indexed inverse component of the brutal tower functor comparison"]
theorem inv_app_app (K : CochainComplex A ℤ) (n : ℕ) :
    ((functorIso (A := A)).inv.app K).app n = (truncIso K n).inv := rfl

/-- The forward functor comparison commutes with the canonical transformations to the source
complex. -/
@[reassoc, stacks 0D8Z "brutal tower functor comparison and source transformation"]
theorem hom_app_comp_toConst (K : CochainComplex A ℤ) :
    (functorIso (A := A)).hom.app K ≫ Trunc.toConst K = toConst K := by
  exact diagramIso.hom_comp_toConst K

/-- The inverse functor comparison commutes with the canonical transformations to the source
complex. -/
@[reassoc, stacks 0D8Z "inverse brutal tower functor comparison and source transformation"]
theorem inv_app_comp_toConst (K : CochainComplex A ℤ) :
    (functorIso (A := A)).inv.app K ≫ toConst K = Trunc.toConst K := by
  exact diagramIso.inv_comp_toConst K

end functorIso

end Tower

end CategoryTheory.CochainComplex.Brutal

end
