module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FinitePart.UnivSpace
/-! # Assembly and universal property of the finite-part groupoid
For separated, locally finite type source and target, the universal finite family
forms a groupoid and maps canonically to the original groupoid (Stacks tag 04RU).
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace AlgebraicGeometry.GroupoidAlgebraicSpace
variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable (G : GroupoidAlgebraicSpace B)
variable [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
variable [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left]
private theorem finitePart_comp_source :
    (finitePart_c G) ≫ (finitePart_s G) = pullback.snd (finitePart_s G) (finitePart_t G) ≫ (finitePart_s G) := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let f : ofOver T.unop ⟶ (pullback (finitePart_s G) (finitePart_t G)).left :=
    yonedaEquiv.symm p
  have hf : yonedaEquiv f = p := Equiv.apply_symm_apply _ _
  have he : (earlierPointOfHom G f).toWithSection =
      ((arrowPointModelEquiv G T.unop).symm
        ((pullback.snd (finitePart_s G) (finitePart_t G)).left.app T p)).toWithSection := by
    unfold earlierPointOfHom arrowPointOfHom
    erw [yonedaEquiv_comp, hf]
    rfl
  change (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
    (unit_source_left G) T.unop).symm
      ((arrowPointModelEquiv G T.unop).symm
        (arrowPointModelEquiv G T.unop (composePointOfHom G f))).toWithSection =
    (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
      (unit_source_left G) T.unop).symm
      ((arrowPointModelEquiv G T.unop).symm
        ((pullback.snd (finitePart_s G) (finitePart_t G)).left.app T p)).toWithSection
  rw [Equiv.symm_apply_apply]
  exact congrArg (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
    (unit_source_left G) T.unop).symm he
private theorem finitePart_comp_target :
    (finitePart_c G) ≫ (finitePart_t G) = pullback.fst (finitePart_s G) (finitePart_t G) ≫ (finitePart_t G) := sorry
private theorem finitePart_identity_source :
    (finitePart_e G) ≫ (finitePart_s G) = 𝟙 (finitePartObject G) := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
    (unit_source_left G) T.unop).symm
      ((arrowPointModelEquiv G T.unop).symm
        (arrowPointModelEquiv G T.unop
          (unitPoint G ((FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
            (unit_source_left G) T.unop) p)))).toWithSection = p
  simp only [Equiv.symm_apply_apply, unitPoint_toWithSection]
private theorem finitePart_identity_target :
    (finitePart_e G) ≫ (finitePart_t G) = 𝟙 (finitePartObject G) := sorry
private theorem finitePart_inverse_source :
    (finitePart_i G) ≫ (finitePart_s G) = (finitePart_t G) := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
    (unit_source_left G) T.unop).symm
      ((arrowPointModelEquiv G T.unop).symm
        (arrowPointModelEquiv G T.unop
          (inversePoint G ((arrowPointModelEquiv G T.unop).symm p)))).toWithSection = _
  simp only [Equiv.symm_apply_apply, inversePoint_toWithSection]
  rfl
private theorem finitePart_inverse_target :
    (finitePart_i G) ≫ (finitePart_t G) = (finitePart_s G) := sorry
private theorem finitePart_associativity :
    ∀ {T : Over B} (a b d : T ⟶ (finitePartArrow G))
      (h_ab : a ≫ (finitePart_s G) = b ≫ (finitePart_t G)) (h_bd : b ≫ (finitePart_s G) = d ≫ (finitePart_t G))
      (h_ab_d : (pullback.lift a b h_ab ≫ (finitePart_c G)) ≫ (finitePart_s G) = d ≫ (finitePart_t G))
      (h_a_bd : a ≫ (finitePart_s G) = (pullback.lift b d h_bd ≫ (finitePart_c G)) ≫ (finitePart_t G)),
      pullback.lift (pullback.lift a b h_ab ≫ (finitePart_c G)) d h_ab_d ≫ (finitePart_c G) =
        pullback.lift a (pullback.lift b d h_bd ≫ (finitePart_c G)) h_a_bd ≫ (finitePart_c G) := sorry
private theorem finitePart_right_identity :
    ∀ {T : Over B} (a : T ⟶ (finitePartArrow G))
      (h : a ≫ (finitePart_s G) = ((a ≫ (finitePart_s G)) ≫ (finitePart_e G)) ≫ (finitePart_t G)),
      pullback.lift a ((a ≫ (finitePart_s G)) ≫ (finitePart_e G)) h ≫ (finitePart_c G) = a := sorry
private theorem finitePart_left_identity :
    ∀ {T : Over B} (a : T ⟶ (finitePartArrow G))
      (h : ((a ≫ (finitePart_t G)) ≫ (finitePart_e G)) ≫ (finitePart_s G) = a ≫ (finitePart_t G)),
      pullback.lift ((a ≫ (finitePart_t G)) ≫ (finitePart_e G)) a h ≫ (finitePart_c G) = a := sorry
private theorem finitePart_inverse_comp :
    ∀ {T : Over B} (a : T ⟶ (finitePartArrow G))
      (h : a ≫ (finitePart_s G) = (a ≫ (finitePart_i G)) ≫ (finitePart_t G)),
      pullback.lift a (a ≫ (finitePart_i G)) h ≫ (finitePart_c G) = (a ≫ (finitePart_t G)) ≫ (finitePart_e G) := sorry
private theorem finitePart_comp_inverse :
    ∀ {T : Over B} (a : T ⟶ (finitePartArrow G))
      (h : (a ≫ (finitePart_i G)) ≫ (finitePart_s G) = a ≫ (finitePart_t G)),
      pullback.lift (a ≫ (finitePart_i G)) a h ≫ (finitePart_c G) = (a ≫ (finitePart_s G)) ≫ (finitePart_e G) := sorry
/-- The finite-part groupoid of a groupoid in algebraic spaces over `B`. -/
def finitePart : GroupoidAlgebraicSpace B where
  U := finitePartObject G
  R := finitePartArrow G
  s := finitePart_s G
  t := finitePart_t G
  c := finitePart_c G
  e := finitePart_e G
  i := finitePart_i G
  comp_source := by exact finitePart_comp_source G
  comp_target := by exact finitePart_comp_target G
  identity_source := by exact finitePart_identity_source G
  identity_target := by exact finitePart_identity_target G
  inverse_source := by exact finitePart_inverse_source G
  inverse_target := by exact finitePart_inverse_target G
  associativity := by exact finitePart_associativity G
  right_identity := by exact finitePart_right_identity G
  left_identity := by exact finitePart_left_identity G
  inverse_comp := by exact finitePart_inverse_comp G
  comp_inverse := by exact finitePart_comp_inverse G
/-- The object space of the finite-part groupoid is the with-section finite-part space. -/
theorem finitePart_U :
    (finitePart G).U.left =
      FinitePart.withSectionSpace G.s.left G.e.left (unit_source_left G) := rfl
/-- The arrow space of the finite-part groupoid is `univSpace G`. -/
theorem finitePart_R : (finitePart G).R.left = univSpace G := rfl
/-- The object component of the canonical morphism lies over `B`. -/
private theorem finitePartHom_obj_w :
    finitePartToU G ≫ G.U.hom = (finitePart G).U.hom := rfl
/-- The arrow component of the canonical morphism lies over `B`. -/
private theorem finitePartHom_arrow_w : univToR G ≫ G.R.hom = (finitePart G).R.hom := rfl
private theorem finitePartHom_map_s :
    (finitePart G).s ≫ (Over.homMk (finitePartToU G) (by exact finitePartHom_obj_w G)) = (Over.homMk (univToR G) (by exact finitePartHom_arrow_w G)) ≫ G.s := by
  apply Over.OverMorphism.ext
  exact sourceLeft_toU G
private theorem finitePartHom_map_t :
    (finitePart G).t ≫ (Over.homMk (finitePartToU G) (by exact finitePartHom_obj_w G)) = (Over.homMk (univToR G) (by exact finitePartHom_arrow_w G)) ≫ G.t := by
  apply Over.OverMorphism.ext
  exact targetLeft_toU G
private theorem finitePartHom_map_c :
    (finitePart G).c ≫ (Over.homMk (univToR G) (by exact finitePartHom_arrow_w G)) =
      composableMap (Over.homMk (finitePartToU G) (by exact finitePartHom_obj_w G)) (Over.homMk (univToR G) (by exact finitePartHom_arrow_w G)) (finitePartHom_map_s G) (finitePartHom_map_t G) ≫ G.c := sorry
/-- The canonical morphism from the finite-part groupoid to `G`. -/
def finitePartHom : Hom (finitePart G) G where
  obj := Over.homMk (finitePartToU G) (by exact finitePartHom_obj_w G)
  arrow := Over.homMk (univToR G) (by exact finitePartHom_arrow_w G)
  map_s := by exact finitePartHom_map_s G
  map_t := by exact finitePartHom_map_t G
  map_c := by exact finitePartHom_map_c G
/-- The object map of `finitePartHom G` is `g : U' ⟶ U`. -/
theorem finitePartHom_obj_left :
    (finitePartHom G).obj.left = finitePartToU G := rfl
/-- The arrow map of `finitePartHom G` sends `(u, Z, z)` to `z`. -/
theorem finitePartHom_arrow_left : (finitePartHom G).arrow.left = univToR G := rfl
/-- The morphism `g : U' ⟶ U` is étale. -/
theorem etale_finitePartHom_obj : AlgebraicSpace.Etale (finitePartHom G).obj.left := by
  exact FinitePart.etale_withSectionToY G.s.left G.e.left (unit_source_left G)
/-- The graph of the base change of `e` along `g`. -/
private theorem unitBaseChange_condition (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left] :
    𝟙 (FinitePart.withSectionSpace G.s.left G.e.left (unit_source_left G)) ≫
        finitePartToU G =
      (finitePartToU G ≫ G.e.left) ≫ G.s.left := by
  simp only [Category.id_comp, Category.assoc, unit_source_left, Category.comp_id]
/-- The base change of the unit `e` along `g : U' ⟶ U`. -/
@[no_expose]
def unitBaseChange :
    FinitePart.withSectionSpace G.s.left G.e.left (unit_source_left G) ⟶
      pullback (finitePartToU G) G.s.left :=
  pullback.lift (𝟙 _) (finitePartToU G ≫ G.e.left) (unitBaseChange_condition G)
/-- The base change of `e` factors through `Z_univ`. -/
theorem unitBaseChange_factors : unitLeft G ≫ univι G = unitBaseChange G := by
  apply pullback.hom_ext
  · calc
      (unitLeft G ≫ univι G) ≫ pullback.fst (finitePartToU G) G.s.left =
          unitLeft G ≫ sourceLeft G := by rw [Category.assoc, univι_fst]
      _ = 𝟙 _ := congrArg (fun f ↦ f.left) (finitePart_identity_source G)
      _ = unitBaseChange G ≫ pullback.fst (finitePartToU G) G.s.left :=
        (pullback.lift_fst _ _ _).symm
  · calc
      (unitLeft G ≫ univι G) ≫ pullback.snd (finitePartToU G) G.s.left =
          unitLeft G ≫ univToR G := Category.assoc _ _ _
      _ = finitePartToU G ≫ G.e.left := unitLeft_toR G
      _ = unitBaseChange G ≫ pullback.snd (finitePartToU G) G.s.left :=
        (pullback.lift_snd _ _ _).symm
/-- The object map `g : U' ⟶ U` of the canonical morphism is
identified with `(R_s / U, e)_fin ⟶ U`. -/
theorem finitePartHom_obj (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    (finitePartHom G).obj.left =
      FinitePart.withSectionToY G.s.left G.e.left (unit_source_left G) := rfl
/-- `univι G` is an open immersion into
`pullback (finitePartHom G).obj.left G.s.left`. -/
theorem isOpenImmersion_univι (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    AlgebraicSpace.IsOpenImmersion (univι G) := sorry
/-- `univι G` is a closed immersion into
`pullback (finitePartHom G).obj.left G.s.left`. -/
theorem isClosedImmersion_univι (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    AlgebraicSpace.IsClosedImmersion (univι G) := sorry
/-- The projection `Z_univ ⟶ U'` is finite. -/
theorem isFinite_univPr (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    AlgebraicSpace.IsFinite
      (univι G ≫ pullback.fst (finitePartHom G).obj.left G.s.left) := sorry
/-- `Z_univ` contains the base change of the unit `e`, and is
the universal such family: an arrow `z` through a with-section pair `p` factors
through `p.Z` if and only if the corresponding point of
`pullback (finitePartHom G).obj.left G.s.left` factors through `univι G`. -/
theorem finitePartHom_univ (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    unitLeft G ≫ univι G = unitBaseChange G ∧
      ∀ {T : Over S}
        (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T)
        (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a),
        factorsThroughOpen G p z ↔
          factorsThroughUnivι G (univPoint G p z hz) := by
  exact ⟨unitBaseChange_factors G, fun p z hz ↦ univPoint_factors_iff G p z hz⟩
/-- The canonical finite-part groupoid morphism has the with-section object map and
universal arrow map. Its object map is étale, and its universal family is open,
closed, finite over the object space, contains the unit, and classifies membership
in every finite family containing the unit. -/
theorem finitePart_spec :
    (finitePartHom G).obj.left =
        FinitePart.withSectionToY G.s.left G.e.left (unit_source_left G) ∧
      (finitePartHom G).arrow.left = univToR G ∧
      AlgebraicSpace.Etale (finitePartHom G).obj.left ∧
      AlgebraicSpace.IsOpenImmersion (univι G) ∧
      AlgebraicSpace.IsClosedImmersion (univι G) ∧
      AlgebraicSpace.IsFinite
        (univι G ≫ pullback.fst (finitePartHom G).obj.left G.s.left) ∧
      unitLeft G ≫ univι G = unitBaseChange G ∧
      ∀ {T : Over S}
        (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T)
        (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a),
        factorsThroughOpen G p z ↔ factorsThroughUnivι G (univPoint G p z hz) := by
  exact ⟨finitePartHom_obj G, finitePartHom_arrow_left G,
    etale_finitePartHom_obj G, isOpenImmersion_univι G,
    isClosedImmersion_univι G, isFinite_univPr G, finitePartHom_univ G⟩
end AlgebraicGeometry.GroupoidAlgebraicSpace
