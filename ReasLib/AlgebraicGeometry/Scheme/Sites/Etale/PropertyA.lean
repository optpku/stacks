module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u w

namespace AlgebraicGeometry

/-- A morphism has Property (A) when every small étale object admits the prescribed
binary coproduct decomposition after étale base change, together with a point above
each chosen point. -/
def hasPropertyA {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (U : X.Etale) (u : U.left),
    ∃ (V : Y.Etale) (W W' : Scheme.{u})
      (e : W ⨿ W' ≅ pullback f V.hom) (h : W ⟶ U.left),
        h ≫ U.hom = coprod.inl ≫ e.hom ≫ pullback.fst f V.hom ∧
        ∃ w : W, h.base w = u

/-- A separated locally quasi-finite morphism has Property (A). -/
theorem hasPropertyA_of_separated_locallyQuasiFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f] :
    hasPropertyA f := sorry

/-- An integral morphism of schemes has Property (A). -/
theorem hasPropertyA_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    hasPropertyA f := sorry

/-- Either geometric hypothesis in Stacks 04C9 implies Property (A). -/
theorem hasPropertyA_of_isIntegralHom_or_separated_locallyQuasiFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : IsIntegralHom f ∨ (IsSeparated f ∧ LocallyQuasiFinite f)) :
    hasPropertyA f := by
  rcases h with h | ⟨hsep, hqf⟩
  · letI := h
    exact hasPropertyA_of_isIntegralHom f
  · letI := hsep
    letI := hqf
    exact hasPropertyA_of_separated_locallyQuasiFinite f

/-- The additive sheaf direct image induced by pullback on the small étale sites. -/
abbrev smallAbelianPushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{w} :=
  (Scheme.smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- Restriction to either member of a disjoint binary covering is epic on an abelian sheaf. -/
theorem smallEtaleSheaf_epi_of_binary_disjoint_cover
    {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{w})
    {A B T : X.Etale} (a : A ⟶ T) (b : B ⟶ T) [Mono a] [Mono b]
    (hc : Set.range a.left ∪ Set.range b.left = Set.univ)
    (hd : Disjoint (Set.range a.left) (Set.range b.left)) :
    Epi (F.obj.map a.op) := by
  let D : Bool → X.Etale := fun i => if i then B else A
  let k : ∀ i, D i ⟶ T := fun i => by
    cases i
    · exact a
    · exact b
  have hk : Sieve.ofArrows D k ∈ X.smallEtaleTopology T := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro t
    have ht : t ∈ Set.range a.left ∪ Set.range b.left := by rw [hc]; trivial
    rcases ht with ht | ht
    · exact Set.mem_iUnion.mpr ⟨false, ht⟩
    · exact Set.mem_iUnion.mpr ⟨true, ht⟩
  let s : ∀ i, F.obj.obj (op A) ⟶ F.obj.obj (op (D i)) := fun i => by
    cases i
    · exact 𝟙 _
    · exact 0
  have hz {Z : X.Etale} (c : Z ⟶ A) (d : Z ⟶ B)
      (h : c ≫ a = d ≫ b) :
      s false ≫ F.obj.map c.op = s true ≫ F.obj.map d.op := by
    have he : IsEmpty Z.left := ⟨fun z => by
      apply Set.disjoint_left.mp hd
      · exact ⟨c.left z, rfl⟩
      · exact ⟨d.left z, (congrArg (fun t : Z ⟶ T => t.left z) h).symm⟩⟩
    apply F.property.hom_ext_ofArrows (fun i : Empty => (isEmptyElim i : T ⟶ Z))
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext z
      exact isEmptyElim z
    · intro i
      exact isEmptyElim i
  have hs : ∀ {Z : X.Etale} {i j : Bool} (c : Z ⟶ D i) (d : Z ⟶ D j),
      c ≫ k i = d ≫ k j → s i ≫ F.obj.map c.op = s j ≫ F.obj.map d.op := by
    intro Z i j c d h
    cases i <;> cases j
    · have hcd : c = d := (cancel_mono a).mp h
      simp [hcd]
    · exact hz c d h
    · exact (hz d c h.symm).symm
    · have hcd : c = d := (cancel_mono b).mp h
      simp [hcd]
  obtain ⟨r, hr, _⟩ := F.property.existsUnique_amalgamation_ofArrows k hk s @hs
  have hr' : r ≫ F.obj.map a.op = 𝟙 _ := hr false
  constructor
  intro Z c d h
  calc
    c = (r ≫ F.obj.map a.op) ≫ c := by rw [hr', Category.id_comp]
    _ = (r ≫ F.obj.map a.op) ≫ d := by simpa only [Category.assoc] using congrArg (fun t => r ≫ t) h
    _ = d := by rw [hr', Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Property (A) detects equality of morphisms by restriction to clopen summands. -/
private theorem smallAbelianPushforward_faithful_of_propertyA_cover
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (hA : hasPropertyA f) : (smallAbelianPushforward f).Faithful := by
  constructor
  intro F G α β hab
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  let R : Sieve U :=
    { arrows := fun Z g => α.hom.app (op U) ≫ G.obj.map g.op =
        β.hom.app (op U) ≫ G.obj.map g.op
      downward_closed := by
        intro Z Z' g hg k
        simpa only [op_comp, Functor.map_comp, Category.assoc] using
          congrArg (fun t => t ≫ G.obj.map k.op) hg }
  have hR : R ∈ X.smallEtaleTopology U := by
    change R ∈ X.smallGrothendieckTopology _ U
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology _ le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology
      (S := X) (P := @Etale) (Q := @Etale) U R).mpr
    intro u
    obtain ⟨V, W, W', e, h, hh, w, hw⟩ := hA U u
    let T : X.Etale := (Scheme.smallEtalePullback f).obj V
    let d : W ⨿ W' ≅ T.left := e ≪≫ pullbackSymmetry f V.hom
    let a₀ : W ⟶ T.left := coprod.inl ≫ d.hom
    let b₀ : W' ⟶ T.left := coprod.inr ≫ d.hom
    have ha₀ : Etale a₀ := by dsimp [a₀]; infer_instance
    have hb₀ : Etale b₀ := by dsimp [b₀]; infer_instance
    let A : X.Etale := .mk (a₀ ≫ T.hom)
    let B : X.Etale := .mk (b₀ ≫ T.hom)
    let a : A ⟶ T := MorphismProperty.Over.homMk a₀
    let b : B ⟶ T := MorphismProperty.Over.homMk b₀
    have hm : h ≫ U.hom = A.hom := by
      simpa [A, a₀, d, T, Scheme.smallEtalePullback, Category.assoc] using hh
    let g : A ⟶ U := MorphismProperty.Over.homMk h hm
    haveI : Mono a := by
      haveI : Mono a₀ := by dsimp [a₀]; infer_instance
      constructor
      intro Z c d hcd
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono a₀).mp (congrArg (fun t : Z ⟶ T => t.left) hcd)
    haveI : Mono b := by
      haveI : Mono b₀ := by dsimp [b₀]; infer_instance
      constructor
      intro Z c d hcd
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono b₀).mp (congrArg (fun t : Z ⟶ T => t.left) hcd)
    have hc : Set.range a.left ∪ Set.range b.left = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨z, hz⟩ := (coprodMk W W').surjective (d.inv t)
      cases z with
      | inl z =>
        left
        refine ⟨z, ?_⟩
        change d.hom ((coprod.inl : W ⟶ W ⨿ W') z) = t
        rw [← coprodMk_inl, hz]
        exact (Scheme.homeoOfIso d).apply_symm_apply t
      | inr z =>
        right
        refine ⟨z, ?_⟩
        change d.hom ((coprod.inr : W' ⟶ W ⨿ W') z) = t
        rw [← coprodMk_inr, hz]
        exact (Scheme.homeoOfIso d).apply_symm_apply t
    have hd : Disjoint (Set.range a.left) (Set.range b.left) := by
      rw [Set.disjoint_left]
      rintro t ⟨x, rfl⟩ ⟨y, hy⟩
      apply inl_ne_inr W W' x y
      apply d.hom.injective
      exact hy.symm
    haveI : Epi (F.obj.map a.op) :=
      smallEtaleSheaf_epi_of_binary_disjoint_cover F a b hc hd
    have ht : α.hom.app (op T) = β.hom.app (op T) :=
      congrArg (fun m => m.hom.app (op V)) hab
    have hαβ : α.hom.app (op A) = β.hom.app (op A) := by
      apply (cancel_epi (F.obj.map a.op)).mp
      rw [α.hom.naturality, β.hom.naturality, ht]
    refine ⟨A, g, w, ?_, inferInstance, hw⟩
    change α.hom.app (op U) ≫ G.obj.map g.op = β.hom.app (op U) ≫ G.obj.map g.op
    rw [← α.hom.naturality, ← β.hom.naturality, hαβ]
  exact G.property.hom_ext ⟨R, hR⟩ _ _ (fun I => I.hf)


/-- Under Property (A), the additive small étale direct image reflects epimorphisms. -/
theorem smallAbelianPushforward_reflectsEpimorphisms
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (hA : hasPropertyA f) :
    (smallAbelianPushforward f).ReflectsEpimorphisms := by
  letI := smallAbelianPushforward_faithful_of_propertyA_cover f hA
  infer_instance

/-- Under Property (A), every component of the additive small étale counit is epic. -/
theorem smallAbelianPushforward_counit_epi
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (hA : hasPropertyA f) :
    ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{w},
      Epi (((Scheme.smallEtalePullback f).sheafAdjunctionContinuous
        AddCommGrpCat.{w} Y.smallEtaleTopology X.smallEtaleTopology).counit.app F) := by
  intro F
  let adj := (Scheme.smallEtalePullback f).sheafAdjunctionContinuous
    AddCommGrpCat.{w} Y.smallEtaleTopology X.smallEtaleTopology
  letI := smallAbelianPushforward_reflectsEpimorphisms f hA
  apply (smallAbelianPushforward f).epi_of_epi_map
  have htri : adj.unit.app ((smallAbelianPushforward f).obj F) ≫
      (smallAbelianPushforward f).map (adj.counit.app F) = 𝟙 _ :=
    adj.right_triangle_components F
  constructor
  intro G a b hab
  exact (Category.id_comp a).symm.trans <|
    (congrArg (fun k => k ≫ a) htri).symm.trans <|
    (Category.assoc _ _ a).trans <|
    (congrArg (fun k => adj.unit.app ((smallAbelianPushforward f).obj F) ≫ k) hab).trans <|
    (Category.assoc _ _ b).symm.trans <|
    (congrArg (fun k => k ≫ b) htri).trans (Category.id_comp b)

/-- Under Property (A), the additive small étale direct image is faithful. -/
theorem smallAbelianPushforward_faithful
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (hA : hasPropertyA f) :
    (smallAbelianPushforward f).Faithful := by
  letI := smallAbelianPushforward_counit_epi f hA
  exact ((Scheme.smallEtalePullback f).sheafAdjunctionContinuous
    AddCommGrpCat.{w} Y.smallEtaleTopology X.smallEtaleTopology).faithful_R_of_epi_counit_app

/-- Under Property (A), the additive small étale direct image reflects monomorphisms. -/
theorem smallAbelianPushforward_reflectsMonomorphisms
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (hA : hasPropertyA f) :
    (smallAbelianPushforward f).ReflectsMonomorphisms := by
  letI := smallAbelianPushforward_faithful f hA
  infer_instance

namespace SmallAbelianPushforward

/-- For an integral or separated locally quasi-finite morphism, every component
of the additive small étale counit is epic. -/
theorem counit_epi
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (h_geometric : IsIntegralHom f ∨ (IsSeparated f ∧ LocallyQuasiFinite f)) :
    ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{w},
      Epi (((Scheme.smallEtalePullback f).sheafAdjunctionContinuous
        AddCommGrpCat.{w} Y.smallEtaleTopology X.smallEtaleTopology).counit.app F) := by
  exact smallAbelianPushforward_counit_epi f
    (hasPropertyA_of_isIntegralHom_or_separated_locallyQuasiFinite f h_geometric)

/-- For an integral or separated locally quasi-finite morphism, the additive
small étale direct image is faithful. -/
theorem faithful
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (h_geometric : IsIntegralHom f ∨ (IsSeparated f ∧ LocallyQuasiFinite f)) :
    (smallAbelianPushforward f).Faithful := by
  exact smallAbelianPushforward_faithful f
    (hasPropertyA_of_isIntegralHom_or_separated_locallyQuasiFinite f h_geometric)

/-- For an integral or separated locally quasi-finite morphism, the additive
small étale direct image reflects monomorphisms. -/
theorem reflectsMonomorphisms
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (h_geometric : IsIntegralHom f ∨ (IsSeparated f ∧ LocallyQuasiFinite f)) :
    (smallAbelianPushforward f).ReflectsMonomorphisms := by
  exact smallAbelianPushforward_reflectsMonomorphisms f
    (hasPropertyA_of_isIntegralHom_or_separated_locallyQuasiFinite f h_geometric)

/-- For an integral or separated locally quasi-finite morphism, the additive
small étale direct image reflects epimorphisms. -/
theorem reflectsEpimorphisms
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    (h_geometric : IsIntegralHom f ∨ (IsSeparated f ∧ LocallyQuasiFinite f)) :
    (smallAbelianPushforward f).ReflectsEpimorphisms := by
  exact smallAbelianPushforward_reflectsEpimorphisms f
    (hasPropertyA_of_isIntegralHom_or_separated_locallyQuasiFinite f h_geometric)

/-- Faithfulness of the additive small étale direct image for an integral
morphism. -/
instance faithful_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    [IsIntegralHom f] :
    (smallAbelianPushforward f).Faithful :=
  faithful f (Or.inl inferInstance)

/-- Faithfulness of the additive small étale direct image for a separated
locally quasi-finite morphism. -/
instance faithful_of_separated_locallyQuasiFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    [IsSeparated f] [LocallyQuasiFinite f] :
    (smallAbelianPushforward f).Faithful :=
  faithful f (Or.inr ⟨inferInstance, inferInstance⟩)

/-- For an integral morphism, every component of the additive small étale counit is epic. -/
instance counit_epi_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    [IsIntegralHom f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) :
    Epi (((Scheme.smallEtalePullback f).sheafAdjunctionContinuous
      AddCommGrpCat.{w} Y.smallEtaleTopology X.smallEtaleTopology).counit.app F) := by
  exact counit_epi f (Or.inl inferInstance) F

/-- For an integral morphism, the additive small étale direct image reflects monomorphisms. -/
theorem reflectsMonomorphisms_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    [IsIntegralHom f] :
    (smallAbelianPushforward f).ReflectsMonomorphisms := by
  exact reflectsMonomorphisms f (Or.inl inferInstance)

/-- For an integral morphism, the additive small étale direct image reflects epimorphisms. -/
theorem reflectsEpimorphisms_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    [IsIntegralHom f] :
    (smallAbelianPushforward f).ReflectsEpimorphisms := by
  exact reflectsEpimorphisms f (Or.inl inferInstance)

end SmallAbelianPushforward

end AlgebraicGeometry
