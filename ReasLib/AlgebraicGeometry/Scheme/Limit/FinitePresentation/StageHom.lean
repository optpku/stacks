module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Stage morphisms along cofiltered affine limits

Morphisms, eventual equality, simultaneous finite equations, and invertibility
for specified finite-presentation stage objects descend along small cofiltered
limits of qcqs schemes with affine transition maps. The directed-set interfaces
are retained. The base-change diagram and open-subscheme descent use only these
results and do not depend on general finite-presentation object descent.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A map between two pullbacks over the same base is determined by its
projection to the original target. -/
theorem pullbackHom_ext {S T : Scheme.{u}} (f : T ⟶ S) (X Y : Over S)
    {a b : (Over.pullback f).obj X ⟶ (Over.pullback f).obj Y}
    (h : a.left ≫ pullback.fst Y.hom f = b.left ≫ pullback.fst Y.hom f) : a = b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact (Over.w a).trans (Over.w b).symm

@[reassoc (attr := simp)]
theorem pullback_map_fst {S T : Scheme.{u}} (f : T ⟶ S) {X Y : Over S} (φ : X ⟶ Y) :
    ((Over.pullback f).map φ).left ≫ pullback.fst Y.hom f =
      pullback.fst X.hom f ≫ φ.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackSymmetry_hom_swap {S T R : Scheme.{u}} (f : T ⟶ S) (g : R ⟶ S) :
    (pullbackSymmetry f g).hom ≫ (pullbackSymmetry g f).hom = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem pullbackComp_hom_fst_fst {S T R : Scheme.{u}} (f : R ⟶ T) (g : T ⟶ S)
    (X : Over S) :
    ((Over.pullbackComp f g).hom.app X).left ≫
        pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g =
      pullback.fst X.hom (f ≫ g) := by
  simp [Over.pullbackComp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem pullbackComp_inv_fst {S T R : Scheme.{u}} (f : R ⟶ T) (g : T ⟶ S)
    (X : Over S) :
    ((Over.pullbackComp f g).inv.app X).left ≫ pullback.fst X.hom (f ≫ g) =
      pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g := by
  simp [Over.pullbackComp]

@[reassoc (attr := simp)]
theorem pullbackComp_hom_snd {S T R : Scheme.{u}} (f : R ⟶ T) (g : T ⟶ S)
    (X : Over S) :
    ((Over.pullbackComp f g).hom.app X).left ≫
        pullback.snd (pullback.snd X.hom g) f = pullback.snd X.hom (f ≫ g) :=
  Over.w _

/-- An equality of maps after base change persists under any further base
change. The comparison is the canonical pullback-composition isomorphism. -/
theorem pullback_map_eq_of_comp {S T R : Scheme.{u}} (g : R ⟶ T) (f : T ⟶ S)
    {X Y : Over S} (φ ψ : X ⟶ Y)
    (h : (Over.pullback f).map φ = (Over.pullback f).map ψ) :
    (Over.pullback (g ≫ f)).map φ = (Over.pullback (g ≫ f)).map ψ := by
  apply (cancel_mono ((Over.pullbackComp g f).hom.app Y)).mp
  rw [(Over.pullbackComp g f).hom.naturality φ, (Over.pullbackComp g f).hom.naturality ψ]
  exact congrArg (fun a ↦ (Over.pullbackComp g f).hom.app X ≫ (Over.pullback g).map a) h

@[reassoc (attr := simp)]
theorem pullback_congr_fst {S T : Scheme.{u}} {f g : T ⟶ S} (h : f = g) (X : Over S) :
    (eqToHom (congrArg (fun F : Over S ⥤ Over T ↦ F.obj X)
      (Over.pullback.congr_simp f g h))).left ≫ pullback.fst X.hom g =
        pullback.fst X.hom f := by
  subst g
  simp

@[reassoc (attr := simp)]
theorem pullback_congr_snd {S T : Scheme.{u}} {f g : T ⟶ S} (h : f = g) (X : Over S) :
    (eqToHom (congrArg (fun F : Over S ⥤ Over T ↦ F.obj X)
      (Over.pullback.congr_simp f g h))).left ≫ pullback.snd X.hom g =
        pullback.snd X.hom f := by
  subst g
  simp

section BaseChange

variable {J : Type u} [Category.{u} J] (D : J ⥤ Scheme.{u}) (i : J)
variable (X : Over (D.obj i))

/-- Later base changes of a specified stage object, regarded over that object.
This uses the actual arrows to the distinguished index. -/
abbrev baseChangeDiagram : Over i ⥤ Over X.left :=
  Over.post D ⋙ Over.pullback X.hom

/-- The specified limit cone after base change to a stage object. -/
abbrev baseChangeCone (c : Cone D) : Cone (baseChangeDiagram D i X) :=
  (Over.pullback X.hom).mapCone ((Over.conePost D i).obj c)

@[simp]
theorem baseChangeDiagram_obj_left (j : Over i) :
    ((baseChangeDiagram D i X).obj j).left = pullback (D.map j.hom) X.hom := rfl

@[simp]
theorem baseChangeDiagram_obj_hom (j : Over i) :
    ((baseChangeDiagram D i X).obj j).hom = pullback.snd (D.map j.hom) X.hom := rfl

@[reassoc (attr := simp)]
theorem baseChangeDiagram_map_snd {j k : Over i} (f : j ⟶ k) :
    ((baseChangeDiagram D i X).map f).left ≫ pullback.snd (D.map k.hom) X.hom =
      pullback.snd (D.map j.hom) X.hom :=
  pullback.lift_snd _ _ _

@[simp]
theorem baseChangeCone_pt_left (c : Cone D) :
    (baseChangeCone D i X c).pt.left = pullback (c.π.app i) X.hom := rfl

@[reassoc (attr := simp)]
theorem baseChangeCone_π_snd (c : Cone D) (j : Over i) :
    ((baseChangeCone D i X c).π.app j).left ≫ pullback.snd (D.map j.hom) X.hom =
      pullback.snd (c.π.app i) X.hom :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem baseChangeCone_π_fst (c : Cone D) (j : Over i) :
    ((baseChangeCone D i X c).π.app j).left ≫ pullback.fst (D.map j.hom) X.hom =
      pullback.fst (c.π.app i) X.hom ≫ c.π.app j.left :=
  pullback.lift_fst _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified cone projection between chart base changes is itself a
base-change square over the projection to the later base. -/
theorem baseChangeCone_π_isPullback (c : Cone D) (j : Over i) :
    IsPullback ((baseChangeCone D i X c).π.app j).left
      (pullback.fst (c.π.app i) X.hom)
      (pullback.fst (D.map j.hom) X.hom) (c.π.app j.left) := by
  apply IsPullback.of_right ?_ (baseChangeCone_π_fst D i X c j)
    (IsPullback.of_hasPullback (D.map j.hom) X.hom).flip
  rw [baseChangeCone_π_snd, c.w j.hom]
  exact (IsPullback.of_hasPullback (c.π.app i) X.hom).flip

/-- A cofiltered limit remains a limit after the above base change. -/
noncomputable def baseChangeConeIsLimit [IsCofiltered J] (c : Cone D) (hc : IsLimit c) :
    IsLimit (baseChangeCone D i X c) :=
  isLimitOfPreserves (Over.pullback X.hom) (Over.isLimitConePost i hc)

variable [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]

theorem baseChangeDiagram_isAffineHom {j k : Over i} (f : j ⟶ k) :
    IsAffineHom ((baseChangeDiagram D i X).map f).left :=
  MorphismProperty.overPullbackMap (P := @IsAffineHom) X.hom
    ((Over.post D).map f) (by change IsAffineHom (D.map f.left); infer_instance)

omit [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)] in
theorem baseChangeDiagram_compactSpace [∀ j : J, CompactSpace (D.obj j)] [QuasiCompact X.hom] (j : Over i) :
    CompactSpace ((baseChangeDiagram D i X).obj j).left := by
  change CompactSpace ↥(pullback (D.map j.hom) X.hom)
  haveI : QuasiCompact (pullback.fst (D.map j.hom) X.hom) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D.map j.hom) X.hom)

omit [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)] in
theorem baseChangeDiagram_quasiSeparatedSpace [∀ j : J, QuasiSeparatedSpace (D.obj j)] [QuasiSeparated X.hom]
    (j : Over i) : QuasiSeparatedSpace ((baseChangeDiagram D i X).obj j).left := by
  change QuasiSeparatedSpace ↥(pullback (D.map j.hom) X.hom)
  haveI : QuasiSeparated (pullback.fst (D.map j.hom) X.hom) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.map j.hom) X.hom)

end BaseChange

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism between two specified limit pullbacks descends to a map from
a later base change of the source to the original target. Both the equation
over the original base and the equation with the specified limit projection
are retained. The source needs only quasi-compactness and quasi-separatedness;
the target needs only local finite presentation. -/
theorem exists_hom_to_stageTarget
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : J, CompactSpace (D.obj j)] [∀ j : J, QuasiSeparatedSpace (D.obj j)]
    (i : J) (X Y : Over (D.obj i)) [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [LocallyOfFinitePresentation Y.hom]
    (φ : (Over.pullback (c.π.app i)).obj X ⟶ (Over.pullback (c.π.app i)).obj Y) :
    ∃ (j : Over i) (g : ((baseChangeDiagram D i X).obj j).left ⟶ Y.left),
      g ≫ Y.hom = ((baseChangeDiagram D i X).obj j).hom ≫ X.hom ∧
        ((baseChangeCone D i X c).π.app j).left ≫ g =
          (pullbackSymmetry (c.π.app i) X.hom).hom ≫
            φ.left ≫ pullback.fst Y.hom (c.π.app i) := by
  let E := baseChangeDiagram D i X
  let e := baseChangeCone D i X c
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E ⋙ Over.forget X.left).map f) :=
    baseChangeDiagram_isAffineHom D i X f
  haveI (j : Over i) : CompactSpace ((E ⋙ Over.forget X.left).obj j) :=
    baseChangeDiagram_compactSpace D i X j
  haveI (j : Over i) : QuasiSeparatedSpace ((E ⋙ Over.forget X.left).obj j) :=
    baseChangeDiagram_quasiSeparatedSpace D i X j
  let t : E ⋙ Over.forget X.left ⟶ (Functor.const _).obj (D.obj i) :=
    E.whiskerLeft (Comma.natTrans _ _) ≫ (Functor.const _).map X.hom
  let a : e.pt.left ⟶ Y.left :=
    (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫ pullback.fst Y.hom (c.π.app i)
  have hφ : φ.left ≫ pullback.snd Y.hom (c.π.app i) =
      pullback.snd X.hom (c.π.app i) := Over.w φ
  have ha : a ≫ Y.hom = pullback.snd (c.π.app i) X.hom ≫ X.hom := by
    calc
      a ≫ Y.hom = (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫
          pullback.fst Y.hom (c.π.app i) ≫ Y.hom := by simp [a]
      _ = (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫
          pullback.snd Y.hom (c.π.app i) ≫ c.π.app i := by rw [pullback.condition]
      _ = (pullbackSymmetry (c.π.app i) X.hom).hom ≫
          pullback.snd X.hom (c.π.app i) ≫ c.π.app i := by rw [reassoc_of% hφ]
      _ = pullback.fst (c.π.app i) X.hom ≫ c.π.app i := by simp
      _ = pullback.snd (c.π.app i) X.hom ≫ X.hom := pullback.condition
  obtain ⟨j, g, hg, hbase⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (E ⋙ Over.forget X.left) t Y.hom ((Over.forget X.left).mapCone e)
    (isLimitOfPreserves (Over.forget X.left) (baseChangeConeIsLimit D i X c hc)) a (by
      ext j
      simpa [E, e, t, Category.assoc] using ha.symm)
  exact ⟨j, g, hbase, hg⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of limit morphisms descends at one common stage, with
both the base equations and the specified limit projections retained.
The sources need only be quasi-compact and quasi-separated, and the targets
need only be locally of finite presentation. -/
theorem exists_hom_to_stageTarget_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    [∀ a, QuasiCompact (X a).hom] [∀ a, QuasiSeparated (X a).hom]
    [∀ a, LocallyOfFinitePresentation (Y a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (X a) ⟶
      (Over.pullback (c.π.app i)).obj (Y a)) :
    ∃ (j : Over i)
      (g : ∀ a, ((baseChangeDiagram D i (X a)).obj j).left ⟶ (Y a).left), ∀ a,
      g a ≫ (Y a).hom = ((baseChangeDiagram D i (X a)).obj j).hom ≫ (X a).hom ∧
        ((baseChangeCone D i (X a) c).π.app j).left ≫ g a =
          (pullbackSymmetry (c.π.app i) (X a).hom).hom ≫
            (φ a).left ≫ pullback.fst (Y a).hom (c.π.app i) := by
  classical
  choose j g hg hlim using fun a ↦ exists_hom_to_stageTarget D c hc i (X a) (Y a) (φ a)
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  refine ⟨k, fun a ↦ ((baseChangeDiagram D i (X a)).map (f a)).left ≫ g a,
    fun a ↦ ⟨?_, ?_⟩⟩
  · rw [Category.assoc, hg a, ← Category.assoc, Over.w]
  · rw [← Category.assoc]
    have hw := congrArg (fun z ↦ z.left) ((baseChangeCone D i (X a) c).w (f a))
    change ((baseChangeCone D i (X a) c).π.app k).left ≫
      ((baseChangeDiagram D i (X a)).map (f a)).left =
        ((baseChangeCone D i (X a) c).π.app (j a)).left at hw
    rw [hw, hlim a]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms between finitely presented objects over one stage of a directed affine limit
that agree after pullback to the limit agree after pullback to some later stage. -/
theorem exists_eq_stage_of_isCofiltered
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j).carrier]
    [∀ j, QuasiSeparatedSpace (D.obj j).carrier]
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    (i : I) (Xi Yi : Over (D.obj i))
    (hXi : Scheme.Hom.FinitePresentation Xi.hom)
    (hYi : Scheme.Hom.FinitePresentation Yi.hom)
    (φ ψ : Xi ⟶ Yi)
    (hφψ : (Over.pullback (c.π.app i)).map φ =
      (Over.pullback (c.π.app i)).map ψ) :
    ∃ (i' : I) (f : i' ⟶ i),
      (Over.pullback (D.map f)).map φ =
        (Over.pullback (D.map f)).map ψ := by
  letI := hXi
  letI := hYi
  let E := baseChangeDiagram D i Xi
  let e := baseChangeCone D i Xi c
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E ⋙ Over.forget Xi.left).map f) :=
    baseChangeDiagram_isAffineHom D i Xi f
  haveI (j : Over i) : CompactSpace ((E ⋙ Over.forget Xi.left).obj j) :=
    baseChangeDiagram_compactSpace D i Xi j
  let t : E ⋙ Over.forget Xi.left ⟶ (Functor.const _).obj (D.obj i) :=
    E.whiskerLeft (Comma.natTrans _ _) ≫ (Functor.const _).map Xi.hom
  have hfst : pullback.fst Xi.hom (c.π.app i) ≫ φ.left =
      pullback.fst Xi.hom (c.π.app i) ≫ ψ.left := by
    have h := congrArg
      (fun α : (Over.pullback (c.π.app i)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Yi ↦
        α.left ≫ pullback.fst Yi.hom (c.π.app i)) hφψ
    exact (pullback_map_fst (c.π.app i) φ).symm.trans
      (h.trans (pullback_map_fst (c.π.app i) ψ))
  obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (E ⋙ Over.forget Xi.left) t Yi.hom
    ((Over.forget Xi.left).mapCone e)
    (isLimitOfPreserves (Over.forget Xi.left) (baseChangeConeIsLimit D i Xi c hc))
    (i := Over.mk (𝟙 i)) (pullback.snd _ _ ≫ φ.left)
    (pullback.snd _ _ ≫ ψ.left) (by simp [t, E]) (by simp [t, E]) (by
      have h := congrArg
        (fun α ↦ (pullbackSymmetry (c.π.app i) Xi.hom).hom ≫ α) hfst
      simpa [e, E, Category.assoc] using h)
  have hstage : pullback.snd (D.map j.hom) Xi.hom ≫ φ.left =
      pullback.snd (D.map j.hom) Xi.hom ≫ ψ.left := by
    change ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom ≫ φ.left =
      ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom ≫ ψ.left at hf
    have hp : ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom =
          pullback.snd (D.map j.hom) Xi.hom := baseChangeDiagram_map_snd D i Xi f
    calc
      pullback.snd (D.map j.hom) Xi.hom ≫ φ.left =
          ((baseChangeDiagram D i Xi).map f).left ≫
            pullback.snd (D.map (𝟙 i)) Xi.hom ≫ φ.left := by
        simpa only [Category.assoc, baseChangeDiagram_obj_left, Over.mk_hom] using
          (congrArg (fun k ↦ k ≫ φ.left) hp).symm
      _ = ((baseChangeDiagram D i Xi).map f).left ≫
          pullback.snd (D.map (𝟙 i)) Xi.hom ≫ ψ.left := hf
      _ = pullback.snd (D.map j.hom) Xi.hom ≫ ψ.left := by
        simpa only [Category.assoc, baseChangeDiagram_obj_left, Over.mk_hom] using
          congrArg (fun k ↦ k ≫ ψ.left) hp
  refine ⟨j.left, j.hom, ?_⟩
  apply pullbackHom_ext (D.map j.hom) Xi Yi
  have h := congrArg
    (fun α ↦ (pullbackSymmetry Xi.hom (D.map j.hom)).hom ≫ α) hstage
  have hfinal : pullback.fst Xi.hom (D.map j.hom) ≫ φ.left =
      pullback.fst Xi.hom (D.map j.hom) ≫ ψ.left := by
    simpa [Category.assoc] using h
  exact (pullback_map_fst (D.map j.hom) φ).trans
    (hfinal.trans (pullback_map_fst (D.map j.hom) ψ).symm)


/-- The directed-set form of eventual equality. -/
theorem exists_eq_stage
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j).carrier]
    [∀ j, QuasiSeparatedSpace (D.obj j).carrier]
    [∀ {j j' : I} (hjj' : j ≤ j'), IsAffineHom (D.map (homOfLE hjj'))]
    (i : I) (Xi Yi : Over (D.obj i))
    (hXi : Scheme.Hom.FinitePresentation Xi.hom)
    (hYi : Scheme.Hom.FinitePresentation Yi.hom)
    (φ ψ : Xi ⟶ Yi)
    (hφψ : (Over.pullback (c.π.app i)).map φ =
      (Over.pullback (c.π.app i)).map ψ) :
    ∃ (i' : I) (hii' : i ≤ i'),
      (Over.pullback (D.map (homOfLE hii'))).map φ =
        (Over.pullback (D.map (homOfLE hii'))).map ψ := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  obtain ⟨j, f, hf⟩ := exists_eq_stage_of_isCofiltered D c hc i Xi Yi hXi hYi φ ψ hφψ
  exact ⟨j, leOfHom f, hf⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many equations between specified stage maps which hold on the
limit hold simultaneously after passage to a single later stage. This is
the eventual commutativity interface for finite gluing diagrams. -/
theorem exists_eq_stage_finite_of_isCofiltered
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    (hX : ∀ a, Scheme.Hom.FinitePresentation (X a).hom)
    (hY : ∀ a, Scheme.Hom.FinitePresentation (Y a).hom)
    (φ ψ : ∀ a, X a ⟶ Y a)
    (hφψ : ∀ a, (Over.pullback (c.π.app i)).map (φ a) =
      (Over.pullback (c.π.app i)).map (ψ a)) :
    ∃ (j : I) (f : j ⟶ i), ∀ a,
      (Over.pullback (D.map f)).map (φ a) =
        (Over.pullback (D.map f)).map (ψ a) := by
  classical
  choose j hj heq using fun a ↦ exists_eq_stage_of_isCofiltered D c hc i (X a) (Y a)
    (hX a) (hY a) (φ a) (ψ a) (hφψ a)
  obtain ⟨k, f, g, hg⟩ := IsCofiltered.wideCospan hj
  refine ⟨k, f, fun a ↦ ?_⟩
  have h := pullback_map_eq_of_comp (D.map (g a)) (D.map (hj a))
    (φ a) (ψ a) (heq a)
  have hcomp : D.map (g a) ≫ D.map (hj a) = D.map f :=
    (D.map_comp _ _).symm.trans (congrArg (fun z ↦ D.map z) (hg a))
  rw [hcomp] at h
  exact h


/-- The directed-set form of simultaneous eventual equality. -/
theorem exists_eq_stage_finite
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j j' : I} (hjj' : j ≤ j'), IsAffineHom (D.map (homOfLE hjj'))]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    (hX : ∀ a, Scheme.Hom.FinitePresentation (X a).hom)
    (hY : ∀ a, Scheme.Hom.FinitePresentation (Y a).hom)
    (φ ψ : ∀ a, X a ⟶ Y a)
    (hφψ : ∀ a, (Over.pullback (c.π.app i)).map (φ a) =
      (Over.pullback (c.π.app i)).map (ψ a)) :
    ∃ (j : I) (hij : i ≤ j), ∀ a,
      (Over.pullback (D.map (homOfLE hij))).map (φ a) =
        (Over.pullback (D.map (homOfLE hij))).map (ψ a) := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  obtain ⟨j, f, hf⟩ :=
    exists_eq_stage_finite_of_isCofiltered D c hc i X Y hX hY φ ψ hφψ
  exact ⟨j, leOfHom f, hf⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism between the limit pullbacks of two finitely presented objects over one stage of
a directed affine limit descends to some later stage. The comparison uses the canonical
pullback-composition isomorphism and the cone relation. -/
theorem exists_hom_stage_of_isCofiltered
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j).carrier]
    [∀ j, QuasiSeparatedSpace (D.obj j).carrier]
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    (i : I) (Xi Yi : Over (D.obj i))
    (hXi : Scheme.Hom.FinitePresentation Xi.hom)
    (hYi : Scheme.Hom.FinitePresentation Yi.hom)
    (φ : (Over.pullback (c.π.app i)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Yi) :
    ∃ (i' : I) (f : i' ⟶ i)
      (hcomp : c.π.app i' ≫ D.map f = c.π.app i)
      (φi' : (Over.pullback (D.map f)).obj Xi ⟶
        (Over.pullback (D.map f)).obj Yi),
      (Over.pullbackComp (c.π.app i') (D.map f)).hom.app Xi ≫
          (Over.pullback (c.π.app i')).map φi' ≫
        (Over.pullbackComp (c.π.app i') (D.map f)).inv.app Yi =
        eqToHom (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Xi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map f)
            (c.π.app i) hcomp)) ≫
          φ ≫
        eqToHom (Eq.symm (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Yi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map f)
            (c.π.app i) hcomp))) := by
  letI := hXi
  letI := hYi
  obtain ⟨j, g, hbase, hlimit⟩ := exists_hom_to_stageTarget D c hc i Xi Yi φ
  let f := D.map j.hom
  let p := c.π.app j.left
  have hcomp : p ≫ f = c.π.app i := c.w j.hom
  let σ := (pullbackSymmetry Xi.hom f).hom
  let gj : (Over.pullback f).obj Xi ⟶ (Over.pullback f).obj Yi :=
    Over.homMk (pullback.lift (σ ≫ g) (pullback.snd Xi.hom f) (by
      calc
        (σ ≫ g) ≫ Yi.hom = σ ≫ pullback.snd f Xi.hom ≫ Xi.hom := by
          simpa [f, Category.assoc] using congrArg (fun k ↦ σ ≫ k) hbase
        _ = pullback.fst Xi.hom f ≫ Xi.hom := by simp [σ]
        _ = pullback.snd Xi.hom f ≫ f := pullback.condition))
  let eX : (Over.pullback (p ≫ f)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Xi :=
    eqToHom (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Xi)
      (Over.pullback.congr_simp _ _ hcomp))
  let eY : (Over.pullback (c.π.app i)).obj Yi ⟶ (Over.pullback (p ≫ f)).obj Yi :=
    eqToHom (Eq.symm (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Yi)
      (Over.pullback.congr_simp _ _ hcomp)))
  have hproj :
      ((Over.pullbackComp p f).hom.app Xi).left ≫
          pullback.fst (pullback.snd Xi.hom f) p ≫ σ =
        eX.left ≫ (pullbackSymmetry Xi.hom (c.π.app i)).hom ≫
          ((baseChangeCone D i Xi c).π.app j).left := by
    apply pullback.hom_ext
    · simp [eX, σ, f, p, Category.assoc, pullback.condition]
      simpa [eX, f, p] using
        congrArg (fun k ↦ k ≫ p) (pullback_congr_snd hcomp Xi).symm
    · simp [eX, σ, f, p, Category.assoc]
      simpa [eX, f, p] using (pullback_congr_fst hcomp Xi).symm
  refine ⟨j.left, j.hom, hcomp, gj, ?_⟩
  apply pullbackHom_ext (p ≫ f) Xi Yi
  simp only [Over.comp_left, Category.assoc]
  change ((Over.pullbackComp p f).hom.app Xi).left ≫
      ((Over.pullback p).map gj).left ≫ ((Over.pullbackComp p f).inv.app Yi).left ≫
        pullback.fst Yi.hom (p ≫ f) =
    eX.left ≫ φ.left ≫ eY.left ≫ pullback.fst Yi.hom (p ≫ f)
  calc
    _ = (((Over.pullbackComp p f).hom.app Xi).left ≫
        pullback.fst (pullback.snd Xi.hom f) p ≫ σ) ≫ g := by
      rw [pullbackComp_inv_fst p f Yi]
      simp [gj, Category.assoc]
    _ = (eX.left ≫ (pullbackSymmetry Xi.hom (c.π.app i)).hom ≫
        ((baseChangeCone D i Xi c).π.app j).left) ≫ g := by rw [hproj]
    _ = eX.left ≫ φ.left ≫ pullback.fst Yi.hom (c.π.app i) := by
      rw [Category.assoc, Category.assoc, hlimit]
      simp only [pullbackSymmetry_hom_swap_assoc]
    _ = eX.left ≫ φ.left ≫ eY.left ≫ pullback.fst Yi.hom (p ≫ f) := by
      simpa [eY, Category.assoc] using
        congrArg (fun k ↦ eX.left ≫ φ.left ≫ k) (pullback_congr_fst hcomp.symm Yi).symm


/-- The directed-set form of morphism descent. -/
theorem exists_hom_stage
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j).carrier]
    [∀ j, QuasiSeparatedSpace (D.obj j).carrier]
    [∀ {j j' : I} (hjj' : j ≤ j'), IsAffineHom (D.map (homOfLE hjj'))]
    (i : I) (Xi Yi : Over (D.obj i))
    (hXi : Scheme.Hom.FinitePresentation Xi.hom)
    (hYi : Scheme.Hom.FinitePresentation Yi.hom)
    (φ : (Over.pullback (c.π.app i)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Yi) :
    ∃ (i' : I) (hii' : i ≤ i')
      (hcomp : c.π.app i' ≫ D.map (homOfLE hii') = c.π.app i)
      (φi' : (Over.pullback (D.map (homOfLE hii'))).obj Xi ⟶
        (Over.pullback (D.map (homOfLE hii'))).obj Yi),
      (Over.pullbackComp (c.π.app i') (D.map (homOfLE hii'))).hom.app Xi ≫
          (Over.pullback (c.π.app i')).map φi' ≫
        (Over.pullbackComp (c.π.app i') (D.map (homOfLE hii'))).inv.app Yi =
        eqToHom (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Xi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map (homOfLE hii'))
            (c.π.app i) hcomp)) ≫
          φ ≫
        eqToHom (Eq.symm (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Yi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map (homOfLE hii'))
            (c.π.app i) hcomp))) := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  obtain ⟨j, f, hcomp, g, hg⟩ :=
    exists_hom_stage_of_isCofiltered D c hc i Xi Yi hXi hYi φ
  exact ⟨j, leOfHom f, hcomp, g, hg⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A specified map between finite-presentation stage objects which is invertible on the limit
is invertible after a transition. Its inverse is descended by morphism descent, and the two
inverse equations are enforced simultaneously by finite eventual equality. -/
theorem exists_isIso_stage_of_isIso_pullback
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    (i : I) (X Y : Over (D.obj i))
    (hX : Scheme.Hom.FinitePresentation X.hom)
    (hY : Scheme.Hom.FinitePresentation Y.hom) (φ : X ⟶ Y)
    (hφ : IsIso ((Over.pullback (c.π.app i)).map φ)) :
    ∃ (j : I) (f : j ⟶ i), IsIso ((Over.pullback (D.map f)).map φ) := by
  letI := hX
  letI := hY
  let R : Over (D.obj i) ⥤ Over c.pt := Over.pullback (c.π.app i)
  letI : IsIso (R.map φ) := hφ
  obtain ⟨j, f, hcomp, ψ, hψ⟩ :=
    exists_hom_stage_of_isCofiltered D c hc i Y X hY hX (inv (R.map φ))
  let P := Over.pullback (D.map f)
  let Q : Over (D.obj j) ⥤ Over c.pt := Over.pullback (c.π.app j)
  let A : Over (D.obj i) ⥤ Over c.pt := Over.pullback (c.π.app j ≫ D.map f)
  let α : A ≅ P ⋙ Q := Over.pullbackComp (c.π.app j) (D.map f)
  let β : A ≅ R := eqToIso (Over.pullback.congr_simp _ _ hcomp)
  have hψ' : α.hom.app Y ≫ Q.map ψ ≫ α.inv.app X =
      β.hom.app Y ≫ inv (R.map φ) ≫ β.inv.app X := by
    simpa [α, β, R, Q, A] using hψ
  have hleft : Q.map (P.map φ ≫ ψ) = Q.map (𝟙 (P.obj X)) := by
    rw [Q.map_comp, Q.map_id]
    apply (cancel_epi (α.hom.app X)).mp
    apply (cancel_mono (α.inv.app X)).mp
    calc
      _ = A.map φ ≫ (α.hom.app Y ≫ Q.map ψ ≫ α.inv.app X) := by
        have hn : A.map φ ≫ α.hom.app Y = α.hom.app X ≫ Q.map (P.map φ) :=
          α.hom.naturality φ
        simpa only [Category.assoc] using
          congrArg (fun t ↦ t ≫ Q.map ψ ≫ α.inv.app X) hn.symm
      _ = A.map φ ≫ β.hom.app Y ≫ inv (R.map φ) ≫ β.inv.app X := by
        rw [hψ']
      _ = 𝟙 _ := by
        rw [reassoc_of% β.hom.naturality φ]
        simp
      _ = _ := by simp
  have hright : Q.map (ψ ≫ P.map φ) = Q.map (𝟙 (P.obj Y)) := by
    rw [Q.map_comp, Q.map_id]
    apply (cancel_epi (α.hom.app Y)).mp
    apply (cancel_mono (α.inv.app Y)).mp
    calc
      _ = (α.hom.app Y ≫ Q.map ψ ≫ α.inv.app X) ≫ A.map φ := by
        have hn : Q.map (P.map φ) ≫ α.inv.app Y = α.inv.app X ≫ A.map φ :=
          α.inv.naturality φ
        simpa only [Category.assoc] using
          congrArg (fun t ↦ α.hom.app Y ≫ Q.map ψ ≫ t) hn
      _ = (β.hom.app Y ≫ inv (R.map φ) ≫ β.inv.app X) ≫ A.map φ := by
        rw [hψ']
      _ = 𝟙 _ := by
        simp only [Category.assoc]
        rw [← β.inv.naturality φ]
        simp only [IsIso.inv_hom_id_assoc, Iso.hom_inv_id_app]
      _ = _ := by simp
  haveI : Scheme.Hom.FinitePresentation (P.obj X).hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd X.hom (D.map f))
    infer_instance
  haveI : Scheme.Hom.FinitePresentation (P.obj Y).hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd Y.hom (D.map f))
    infer_instance
  let Z : Bool → Over (D.obj j) := Bool.rec (P.obj Y) (P.obj X)
  let a : ∀ b, Z b ⟶ Z b
    | false => ψ ≫ P.map φ
    | true => P.map φ ≫ ψ
  obtain ⟨k, g, hg⟩ := exists_eq_stage_finite_of_isCofiltered D c hc j Z Z
    (fun b ↦ by cases b <;> dsimp [Z] <;> infer_instance)
    (fun b ↦ by cases b <;> dsimp [Z] <;> infer_instance)
    a (fun _ ↦ 𝟙 _) (fun b ↦ by
      cases b
      · exact hright
      · exact hleft)
  let T := Over.pullback (D.map g)
  let e : T.obj (P.obj X) ≅ T.obj (P.obj Y) :=
    { hom := T.map (P.map φ)
      inv := T.map ψ
      hom_inv_id := by simpa [T, a, Z] using hg true
      inv_hom_id := by simpa [T, a, Z] using hg false }
  haveI : IsIso ((P ⋙ T).map φ) :=
    ⟨⟨T.map ψ, e.hom_inv_id, e.inv_hom_id⟩⟩
  refine ⟨k, g ≫ f, ?_⟩
  rw [D.map_comp]
  exact (NatIso.isIso_map_iff (Over.pullbackComp (D.map g) (D.map f)) φ).mpr
    inferInstance

/-- The base change of an open subscheme is the inverse-image open subscheme, with its
specified structure morphism to the new base. -/
noncomputable def pullbackOpenIso {S T : Scheme.{u}} (f : T ⟶ S) (U : S.Opens) :
    (Over.pullback f).obj (Over.mk U.ι) ≅ Over.mk (f ⁻¹ᵁ U).ι :=
  Over.isoMk (pullbackSymmetry U.ι f ≪≫ pullbackRestrictIsoRestrict f U)
    (by
      change ((pullbackSymmetry U.ι f).hom ≫
        (pullbackRestrictIsoRestrict f U).hom) ≫ (f ⁻¹ᵁ U).ι = pullback.snd U.ι f
      rw [Category.assoc, pullbackRestrictIsoRestrict_hom_ι,
        pullbackSymmetry_hom_comp_fst])

/-- The canonical comparison of pullbacks along equal structure morphisms. -/
def pullbackCongrIso {S T : Scheme.{u}} (f g : T ⟶ S) (h : f = g) (X : Over S) :
    (Over.pullback f).obj X ≅ (Over.pullback g).obj X :=
  eqToIso (congrArg (fun F : Over S ⥤ Over T ↦ F.obj X)
    (Over.pullback.congr_simp f g h))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified base-change comparison obtained by pasting a pullback
square with the pullback defining an object of an over category. -/
def pullbackOverSquareIso {S T U V : Scheme.{u}}
    {f : T ⟶ S} {g : V ⟶ U} {t : V ⟶ T} {s : U ⟶ S}
    (h : IsPullback g t s f) (X : Over U) :
    (Over.pullback f).obj ((Over.map s).obj X) ≅
      (Over.map t).obj ((Over.pullback g).obj X) := by
  let hp := (IsPullback.of_hasPullback X.hom g).paste_vert h
  exact Over.isoMk (hp.isoIsPullback _ _
    (IsPullback.of_hasPullback (X.hom ≫ s) f)).symm (by simp)

@[reassoc (attr := simp)]
theorem pullbackOverSquareIso_hom_fst {S T U V : Scheme.{u}}
    {f : T ⟶ S} {g : V ⟶ U} {t : V ⟶ T} {s : U ⟶ S}
    (h : IsPullback g t s f) (X : Over U) :
    (pullbackOverSquareIso h X).hom.left ≫ pullback.fst X.hom g =
      pullback.fst (X.hom ≫ s) f := by
  exact ((IsPullback.of_hasPullback X.hom g).paste_vert h).isoIsPullback_inv_fst _ _
    (IsPullback.of_hasPullback (X.hom ≫ s) f)

/-- Pulling back an object over an open commutes with composing its
structure morphism with the open inclusion. -/
def pullbackOverOpenIso {S T : Scheme.{u}} (f : T ⟶ S) (U : S.Opens)
    (X : Over U.toScheme) :
    (Over.pullback f).obj ((Over.map U.ι).obj X) ≅
      (Over.map (f ⁻¹ᵁ U).ι).obj ((Over.pullback (f ∣_ U)).obj X) :=
  pullbackOverSquareIso (isPullback_morphismRestrict f U) X

/-- Open immersion of the structure morphism is invariant under an isomorphism over the base. -/
theorem isOpenImmersion_hom_of_iso {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) (hY : IsOpenImmersion Y.hom) : IsOpenImmersion X.hom := by
  letI := hY
  haveI : IsIso e.hom.left := Functor.map_isIso (Over.forget S) e.hom
  rw [← Over.w e.hom]
  infer_instance

/-- An open immersion obtained by a base change remains an open immersion after a further
base change, using the canonical comparison between the two pullbacks. -/
theorem isOpenImmersion_pullback_comp {S T R : Scheme.{u}}
    (f : T ⟶ S) (g : R ⟶ T) (X : Over S)
    (hX : IsOpenImmersion ((Over.pullback f).obj X).hom) :
    IsOpenImmersion ((Over.pullback (g ≫ f)).obj X).hom := by
  letI := hX
  apply isOpenImmersion_hom_of_iso ((Over.pullbackComp g f).app X)
  change IsOpenImmersion (pullback.snd ((Over.pullback f).obj X).hom g)
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite-presentation stage object whose structure morphism is an open immersion on the
limit becomes an open subscheme at a later stage. The open is obtained by descending the
quasi-compact image on the limit; the comparison is descended as an actual isomorphism. -/
theorem exists_isOpenImmersion_stage_of_pullback
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    (i : I) (X : Over (D.obj i)) (hX : Scheme.Hom.FinitePresentation X.hom)
    (hlim : IsOpenImmersion ((Over.pullback (c.π.app i)).obj X).hom) :
    ∃ (j : I) (f : j ⟶ i), IsOpenImmersion ((Over.pullback (D.map f)).obj X).hom := by
  letI := hX
  let Xlim : Over c.pt := (Over.pullback (c.π.app i)).obj X
  letI : IsOpenImmersion Xlim.hom := hlim
  letI : CompactSpace c.pt := Scheme.compactSpace_of_isLimit D c hc
  haveI : CompactSpace Xlim.left := by
    change CompactSpace ↥(pullback (C := Scheme.{u}) X.hom (c.π.app i))
    haveI : QuasiCompact (pullback.snd X.hom (c.π.app i)) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (Y := c.pt)
      (pullback.snd X.hom (c.π.app i))
  let U : c.pt.Opens := Xlim.hom.opensRange
  have hU : IsCompact (U : Set c.pt) := isCompact_range Xlim.hom.continuous
  obtain ⟨j, V, hV, hVU⟩ := exists_preimage_eq D c hc U hU
  obtain ⟨k, ki, kj, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  let W : (D.obj k).Opens := D.map kj ⁻¹ᵁ V
  have hW : IsCompact (W : Set (D.obj k)) :=
    (D.map kj).isCompact_preimage hV
  have hWU : c.π.app k ⁻¹ᵁ W = U := by
    rw [← Scheme.Hom.comp_preimage, c.w kj, hVU]
  let Xk := (Over.pullback (D.map ki)).obj X
  let Wk : Over (D.obj k) := Over.mk W.ι
  haveI : Scheme.Hom.FinitePresentation Xk.hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd X.hom (D.map ki))
    infer_instance
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp hW
  haveI : Scheme.Hom.FinitePresentation Wk.hom := by
    change Scheme.Hom.FinitePresentation W.ι
    infer_instance
  let eX : (Over.pullback (c.π.app k)).obj Xk ≅ Xlim :=
    (Over.pullbackComp (c.π.app k) (D.map ki)).symm.app X ≪≫
      eqToIso (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj X)
        (Over.pullback.congr_simp _ _ (c.w ki)))
  let eU : Xlim ≅ Over.mk U.ι := Over.isoMk Xlim.hom.isoOpensRange (by simp [U])
  let eW : (Over.pullback (c.π.app k)).obj Wk ≅ Over.mk U.ι :=
    pullbackOpenIso (c.π.app k) W ≪≫
      eqToIso (congrArg (fun A : c.pt.Opens ↦ Over.mk A.ι) hWU)
  let e := eX ≪≫ eU ≪≫ eW.symm
  obtain ⟨m, f, hcomp, φ, hφ⟩ := exists_hom_stage_of_isCofiltered D c hc k Xk Wk
    inferInstance inferInstance e.hom
  let S := Over.pullback (D.map f)
  let Q := Over.pullback (c.π.app m)
  let α := Over.pullbackComp (c.π.app m) (D.map f)
  let β : Over.pullback (c.π.app m ≫ D.map f) ≅ Over.pullback (c.π.app k) :=
    eqToIso (Over.pullback.congr_simp _ _ hcomp)
  have hφ' : Q.map φ = α.inv.app Xk ≫ β.hom.app Xk ≫ e.hom ≫
      β.inv.app Wk ≫ α.hom.app Wk := by
    apply (cancel_epi (α.hom.app Xk)).mp
    apply (cancel_mono (α.inv.app Wk)).mp
    simpa [α, β, Q, Category.assoc] using hφ
  have hφiso : IsIso (Q.map φ) := by
    rw [hφ']
    infer_instance
  haveI : Scheme.Hom.FinitePresentation (S.obj Xk).hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd Xk.hom (D.map f))
    infer_instance
  haveI : Scheme.Hom.FinitePresentation (S.obj Wk).hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd Wk.hom (D.map f))
    infer_instance
  obtain ⟨n, g, hg⟩ := exists_isIso_stage_of_isIso_pullback D c hc m
    (S.obj Xk) (S.obj Wk) inferInstance inferInstance φ hφiso
  let T := Over.pullback (D.map g)
  letI : IsIso (T.map φ) := hg
  have hWn : IsOpenImmersion (T.obj (S.obj Wk)).hom := by
    change IsOpenImmersion (pullback.snd (pullback.snd W.ι (D.map f)) (D.map g))
    infer_instance
  have hXn : IsOpenImmersion (T.obj (S.obj Xk)).hom :=
    isOpenImmersion_hom_of_iso (asIso (T.map φ)) hWn
  refine ⟨n, g ≫ f ≫ ki, ?_⟩
  rw [D.map_comp, D.map_comp]
  let ecomp : (Over.pullback (D.map g ≫ (D.map f ≫ D.map ki))).obj X ≅
      T.obj (S.obj Xk) :=
    (Over.pullbackComp (D.map g) (D.map f ≫ D.map ki)).app X ≪≫
      T.mapIso ((Over.pullbackComp (D.map f) (D.map ki)).app X)
  exact isOpenImmersion_hom_of_iso ecomp hXn



/-- The canonical comparison from a pullback to the limit to the iterated
pullback through a specified stage. It records the actual cone equation. -/
def limitPullbackComparison
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (j : Over i) :
    Over.pullback (c.π.app i) ≅
      Over.pullback (D.map j.hom) ⋙ Over.pullback (c.π.app j.left) :=
  eqToIso (Over.pullback.congr_simp _ _ (c.w j.hom).symm) ≪≫
    Over.pullbackComp (c.π.app j.left) (D.map j.hom)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem limitPullbackComparison_hom_projection
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (j : Over i) (X : Over (D.obj i)) :
    ((limitPullbackComparison D c i j).hom.app X).left ≫
        pullback.fst (pullback.snd X.hom (D.map j.hom)) (c.π.app j.left) =
      (pullbackSymmetry X.hom (c.π.app i)).hom ≫
        ((baseChangeCone D i X c).π.app j).left ≫
        (pullbackSymmetry (D.map j.hom) X.hom).hom := by
  let hcomp := c.w j.hom
  apply pullback.hom_ext
  · simpa [limitPullbackComparison, Category.assoc] using
      pullback_congr_fst hcomp.symm X
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd,
      baseChangeCone_π_fst, pullbackSymmetry_hom_comp_snd_assoc]
    have hw := Over.w ((limitPullbackComparison D c i j).hom.app X)
    change ((limitPullbackComparison D c i j).hom.app X).left ≫
      pullback.snd (pullback.snd X.hom (D.map j.hom)) (c.π.app j.left) =
        pullback.snd X.hom (c.π.app i) at hw
    rw [pullback.condition, ← Category.assoc, hw]
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite morphism descent with the full canonical pullback comparison,
rather than only its projection to the original target. -/
theorem exists_hom_stage_finite_with_comparison
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    [∀ a, QuasiCompact (X a).hom] [∀ a, QuasiSeparated (X a).hom]
    [∀ a, LocallyOfFinitePresentation (Y a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (X a) ⟶
      (Over.pullback (c.π.app i)).obj (Y a)) :
    ∃ (j : Over i)
      (t : ∀ a, (Over.pullback (D.map j.hom)).obj (X a) ⟶
        (Over.pullback (D.map j.hom)).obj (Y a)), ∀ a,
      (limitPullbackComparison D c i j).hom.app (X a) ≫
          (Over.pullback (c.π.app j.left)).map (t a) =
        φ a ≫ (limitPullbackComparison D c i j).hom.app (Y a) := by
  obtain ⟨j, g, hg⟩ := exists_hom_to_stageTarget_finite D c hc i X Y φ
  let f := D.map j.hom
  have hbase (a) :
      ((pullbackSymmetry (X a).hom f).hom ≫ g a) ≫ (Y a).hom =
        pullback.snd (X a).hom f ≫ f := by
    rw [Category.assoc, (hg a).1]
    change (pullbackSymmetry (X a).hom f).hom ≫
      (pullback.snd f (X a).hom ≫ (X a).hom) = _
    rw [← Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.condition]
  let t (a) : (Over.pullback f).obj (X a) ⟶ (Over.pullback f).obj (Y a) :=
    Over.homMk (pullback.lift
      ((pullbackSymmetry (X a).hom f).hom ≫ g a)
      (pullback.snd (X a).hom f) (hbase a))
  refine ⟨j, t, fun a ↦ ?_⟩
  apply (cancel_mono ((limitPullbackComparison D c i j).inv.app (Y a))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  apply pullbackHom_ext (c.π.app i) (X a) (Y a)
  have hinv : ((limitPullbackComparison D c i j).inv.app (Y a)).left ≫
      pullback.fst (Y a).hom (c.π.app i) =
        pullback.fst (pullback.snd (Y a).hom f) (c.π.app j.left) ≫
          pullback.fst (Y a).hom f := by
    apply (cancel_epi ((limitPullbackComparison D c i j).hom.app (Y a)).left).mp
    rw [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id_app]
    simp [limitPullbackComparison_hom_projection_assoc, f, Category.assoc]
  have hmap := pullback_map_fst (c.π.app j.left) (t a)
  change ((Over.pullback (c.π.app j.left)).map (t a)).left ≫
      pullback.fst (pullback.snd (Y a).hom f) (c.π.app j.left) =
    pullback.fst (pullback.snd (X a).hom f) (c.π.app j.left) ≫ (t a).left at hmap
  simp only [Over.comp_left, Category.assoc]
  rw [hinv, reassoc_of% hmap, ← Category.assoc,
    limitPullbackComparison_hom_projection]
  simp only [t, f, Category.assoc, Over.homMk_left, pullback.lift_fst,
    pullbackSymmetry_hom_swap_assoc]
  rw [(hg a).2]
  simp only [Category.assoc, pullbackSymmetry_hom_swap_assoc]

/-- The specified comparison from an iterated pullback to the pullback at the original
stage. It uses the cone equation, rather than an independently chosen isomorphism. -/
def limitPullbackComparisonIso
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (f : j ⟶ i) (X : Over (D.obj i)) :
    (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map f)).obj X) ≅
      (Over.pullback (c.π.app i)).obj X :=
  (Over.pullbackComp (c.π.app j) (D.map f)).symm.app X ≪≫
    pullbackCongrIso _ _ (c.w f) X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem limitPullbackComparisonIso_hom_fst
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (f : j ⟶ i) (X : Over (D.obj i)) :
    (limitPullbackComparisonIso D c f X).hom.left ≫ pullback.fst X.hom (c.π.app i) =
      pullback.fst ((Over.pullback (D.map f)).obj X).hom (c.π.app j) ≫
        pullback.fst X.hom (D.map f) := by
  calc
    _ = ((Over.pullbackComp (c.π.app j) (D.map f)).inv.app X).left ≫
        pullback.fst X.hom (c.π.app j ≫ D.map f) := by
      exact congrArg
        (fun z ↦ ((Over.pullbackComp (c.π.app j) (D.map f)).inv.app X).left ≫ z)
        (pullback_congr_fst (c.w f) X)
    _ = _ := pullbackComp_inv_fst (c.π.app j) (D.map f) X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem limitPullbackComparisonIso_naturality
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (f : j ⟶ i) {X Y : Over (D.obj i)} (φ : X ⟶ Y) :
    (Over.pullback (c.π.app j)).map ((Over.pullback (D.map f)).map φ) ≫
        (limitPullbackComparisonIso D c f Y).hom =
      (limitPullbackComparisonIso D c f X).hom ≫ (Over.pullback (c.π.app i)).map φ := by
  let α : Over.pullback (D.map f) ⋙ Over.pullback (c.π.app j) ≅
      Over.pullback (c.π.app i) := (Over.pullbackComp (c.π.app j) (D.map f)).symm ≪≫
    eqToIso (Over.pullback.congr_simp _ _ (c.w f))
  simpa only [α, limitPullbackComparisonIso, pullbackCongrIso, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, Iso.app_hom,
    eqToIso.hom, eqToHom_app, Functor.comp_map, Functor.comp_obj] using α.hom.naturality φ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many maps between specified models descend to one common later stage,
with their specified limit comparisons. A wide cospan in the index category keeps all
arrows to the original stage equal, even when the index category is not a preorder. -/
theorem exists_hom_stage_finite_of_isCofiltered
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    (hX : ∀ a, Scheme.Hom.FinitePresentation (X a).hom)
    (hY : ∀ a, Scheme.Hom.FinitePresentation (Y a).hom)
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (X a) ⟶
      (Over.pullback (c.π.app i)).obj (Y a)) :
    ∃ (j : I) (f : j ⟶ i)
      (ψ : ∀ a, (Over.pullback (D.map f)).obj (X a) ⟶
        (Over.pullback (D.map f)).obj (Y a)),
      ∀ a, (Over.pullback (c.π.app j)).map (ψ a) ≫
          (limitPullbackComparisonIso D c f (Y a)).hom =
        (limitPullbackComparisonIso D c f (X a)).hom ≫ φ a := by
  classical
  choose j f hcomp ψ hψ using fun a ↦
    exists_hom_stage_of_isCofiltered D c hc i (X a) (Y a) (hX a) (hY a) (φ a)
  obtain ⟨k, g, t, ht⟩ := IsCofiltered.wideCospan f
  let e (a : ι) (Z : Over (D.obj i)) :
      (Over.pullback (D.map g)).obj Z ≅
        (Over.pullback (D.map (t a))).obj ((Over.pullback (D.map (f a))).obj Z) :=
    pullbackCongrIso _ _ ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z ≪≫
      (Over.pullbackComp (D.map (t a)) (D.map (f a))).app Z
  let χ (a : ι) := (e a (X a)).hom ≫
    (Over.pullback (D.map (t a))).map (ψ a) ≫ (e a (Y a)).inv
  refine ⟨k, g, χ, fun a ↦ ?_⟩
  let P := Over.pullback (D.map (f a))
  let Q := Over.pullback (c.π.app (j a))
  have hψ' : Q.map (ψ a) ≫ (limitPullbackComparisonIso D c (f a) (Y a)).hom =
      (limitPullbackComparisonIso D c (f a) (X a)).hom ≫ φ a := by
    apply (cancel_epi ((Over.pullbackComp (c.π.app (j a)) (D.map (f a))).hom.app
      (X a))).mp
    have h := congrArg (fun z ↦ z ≫ (pullbackCongrIso _ _ (c.w (f a)) (Y a)).hom)
      (hψ a)
    simpa [Q, limitPullbackComparisonIso, pullbackCongrIso, Category.assoc] using h
  have he' (Z : Over (D.obj i)) :
      (e a Z).hom.left ≫ pullback.fst (P.obj Z).hom (D.map (t a)) ≫
          pullback.fst Z.hom (D.map (f a)) = pullback.fst Z.hom (D.map g) := by
    calc
      _ = (pullbackCongrIso _ _
          ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z).hom.left ≫
            pullback.fst Z.hom (D.map (t a) ≫ D.map (f a)) := by
        exact congrArg (fun z ↦ (pullbackCongrIso _ _
          ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z).hom.left ≫ z)
          (pullbackComp_hom_fst_fst (D.map (t a)) (D.map (f a)) Z)
      _ = _ := pullback_congr_fst
        ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z
  have he (Z : Over (D.obj i)) :
      (Over.pullback (c.π.app k)).map (e a Z).hom ≫
          (limitPullbackComparisonIso D c (t a) (P.obj Z)).hom ≫
          (limitPullbackComparisonIso D c (f a) Z).hom =
        (limitPullbackComparisonIso D c g Z).hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · dsimp only [P]
      simp only [Over.comp_left, Category.assoc, limitPullbackComparisonIso_hom_fst,
        limitPullbackComparisonIso_hom_fst_assoc, pullback_map_fst_assoc]
      exact congrArg (fun z ↦
        pullback.fst ((Over.pullback (D.map g)).obj Z).hom (c.π.app k) ≫ z) (he' Z)
    · exact (Over.w _).trans (Over.w _).symm
  have hnat := limitPullbackComparisonIso_naturality D c (t a) (ψ a)
  dsimp only [χ]
  rw [Functor.map_comp, Functor.map_comp]
  rw [← he (Y a)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hnat, hψ']
  simpa only [Category.assoc] using
    congrArg (fun z ↦ z ≫ φ a) (he (X a))

/-- A later base change of an absolutely quasi-compact source is quasi-compact,
without any compactness condition on the base. -/
theorem baseChangeDiagram_compactSpace_of_source
    {J : Type u} [Category.{u} J] (D : J ⥤ Scheme.{u}) (i : J)
    (X : Over (D.obj i)) [CompactSpace X.left]
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)] (j : Over i) :
    CompactSpace ((baseChangeDiagram D i X).obj j).left := by
  change CompactSpace ↥(pullback (D.map j.hom) X.hom)
  haveI : IsAffineHom (pullback.snd (D.map j.hom) X.hom) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) X.hom)

/-- A later base change of an absolutely quasi-separated source is
quasi-separated, without any separation condition on the base. -/
theorem baseChangeDiagram_quasiSeparatedSpace_of_source
    {J : Type u} [Category.{u} J] (D : J ⥤ Scheme.{u}) (i : J)
    (X : Over (D.obj i)) [QuasiSeparatedSpace X.left]
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)] (j : Over i) :
    QuasiSeparatedSpace ((baseChangeDiagram D i X).obj j).left := by
  change QuasiSeparatedSpace ↥(pullback (D.map j.hom) X.hom)
  haveI : IsAffineHom (pullback.snd (D.map j.hom) X.hom) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map j.hom) X.hom)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms descend from a qcqs source to a locally finitely presented target over an arbitrary base. The comparison retains both projection equations. -/
theorem exists_hom_to_stageTarget_of_qcqs_source
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : J) (X Y : Over (D.obj i)) [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [LocallyOfFinitePresentation Y.hom]
    (φ : (Over.pullback (c.π.app i)).obj X ⟶ (Over.pullback (c.π.app i)).obj Y) :
    ∃ (j : Over i) (g : ((baseChangeDiagram D i X).obj j).left ⟶ Y.left),
      g ≫ Y.hom = ((baseChangeDiagram D i X).obj j).hom ≫ X.hom ∧
        ((baseChangeCone D i X c).π.app j).left ≫ g =
          (pullbackSymmetry (c.π.app i) X.hom).hom ≫
            φ.left ≫ pullback.fst Y.hom (c.π.app i) := by
  let E := baseChangeDiagram D i X
  let e := baseChangeCone D i X c
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E ⋙ Over.forget X.left).map f) :=
    baseChangeDiagram_isAffineHom D i X f
  haveI (j : Over i) : CompactSpace ((E ⋙ Over.forget X.left).obj j) :=
    baseChangeDiagram_compactSpace_of_source D i X j
  haveI (j : Over i) : QuasiSeparatedSpace ((E ⋙ Over.forget X.left).obj j) :=
    baseChangeDiagram_quasiSeparatedSpace_of_source D i X j
  let t : E ⋙ Over.forget X.left ⟶ (Functor.const _).obj (D.obj i) :=
    E.whiskerLeft (Comma.natTrans _ _) ≫ (Functor.const _).map X.hom
  let a : e.pt.left ⟶ Y.left :=
    (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫ pullback.fst Y.hom (c.π.app i)
  have hφ : φ.left ≫ pullback.snd Y.hom (c.π.app i) =
      pullback.snd X.hom (c.π.app i) := Over.w φ
  have ha : a ≫ Y.hom = pullback.snd (c.π.app i) X.hom ≫ X.hom := by
    calc
      a ≫ Y.hom = (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫
          pullback.fst Y.hom (c.π.app i) ≫ Y.hom := by simp [a]
      _ = (pullbackSymmetry (c.π.app i) X.hom).hom ≫ φ.left ≫
          pullback.snd Y.hom (c.π.app i) ≫ c.π.app i := by rw [pullback.condition]
      _ = (pullbackSymmetry (c.π.app i) X.hom).hom ≫
          pullback.snd X.hom (c.π.app i) ≫ c.π.app i := by rw [reassoc_of% hφ]
      _ = pullback.fst (c.π.app i) X.hom ≫ c.π.app i := by simp
      _ = pullback.snd (c.π.app i) X.hom ≫ X.hom := pullback.condition
  obtain ⟨j, g, hg, hbase⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (E ⋙ Over.forget X.left) t Y.hom ((Over.forget X.left).mapCone e)
    (isLimitOfPreserves (Over.forget X.left) (baseChangeConeIsLimit D i X c hc)) a (by
      ext j
      simpa [E, e, t, Category.assoc] using ha.symm)
  exact ⟨j, g, hbase, hg⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality is eventual for a qcqs source and a locally finite type target over an arbitrary base. -/
theorem exists_eq_stage_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    (i : I) (Xi Yi : Over (D.obj i))
    [CompactSpace Xi.left] [QuasiSeparatedSpace Xi.left]
    [LocallyOfFiniteType Yi.hom]
    (φ ψ : Xi ⟶ Yi)
    (hφψ : (Over.pullback (c.π.app i)).map φ =
      (Over.pullback (c.π.app i)).map ψ) :
    ∃ (i' : I) (f : i' ⟶ i),
      (Over.pullback (D.map f)).map φ =
        (Over.pullback (D.map f)).map ψ := by
  let E := baseChangeDiagram D i Xi
  let e := baseChangeCone D i Xi c
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E ⋙ Over.forget Xi.left).map f) :=
    baseChangeDiagram_isAffineHom D i Xi f
  haveI (j : Over i) : CompactSpace ((E ⋙ Over.forget Xi.left).obj j) :=
    baseChangeDiagram_compactSpace_of_source D i Xi j
  let t : E ⋙ Over.forget Xi.left ⟶ (Functor.const _).obj (D.obj i) :=
    E.whiskerLeft (Comma.natTrans _ _) ≫ (Functor.const _).map Xi.hom
  have hfst : pullback.fst Xi.hom (c.π.app i) ≫ φ.left =
      pullback.fst Xi.hom (c.π.app i) ≫ ψ.left := by
    have h := congrArg
      (fun α : (Over.pullback (c.π.app i)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Yi ↦
        α.left ≫ pullback.fst Yi.hom (c.π.app i)) hφψ
    exact (pullback_map_fst (c.π.app i) φ).symm.trans
      (h.trans (pullback_map_fst (c.π.app i) ψ))
  obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (E ⋙ Over.forget Xi.left) t Yi.hom
    ((Over.forget Xi.left).mapCone e)
    (isLimitOfPreserves (Over.forget Xi.left) (baseChangeConeIsLimit D i Xi c hc))
    (i := Over.mk (𝟙 i)) (pullback.snd _ _ ≫ φ.left)
    (pullback.snd _ _ ≫ ψ.left) (by simp [t, E]) (by simp [t, E]) (by
      have h := congrArg
        (fun α ↦ (pullbackSymmetry (c.π.app i) Xi.hom).hom ≫ α) hfst
      simpa [e, E, Category.assoc] using h)
  have hstage : pullback.snd (D.map j.hom) Xi.hom ≫ φ.left =
      pullback.snd (D.map j.hom) Xi.hom ≫ ψ.left := by
    change ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom ≫ φ.left =
      ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom ≫ ψ.left at hf
    have hp : ((baseChangeDiagram D i Xi).map f).left ≫
        pullback.snd (D.map (𝟙 i)) Xi.hom =
          pullback.snd (D.map j.hom) Xi.hom := baseChangeDiagram_map_snd D i Xi f
    calc
      pullback.snd (D.map j.hom) Xi.hom ≫ φ.left =
          ((baseChangeDiagram D i Xi).map f).left ≫
            pullback.snd (D.map (𝟙 i)) Xi.hom ≫ φ.left := by
        simpa only [Category.assoc, baseChangeDiagram_obj_left, Over.mk_hom] using
          (congrArg (fun k ↦ k ≫ φ.left) hp).symm
      _ = ((baseChangeDiagram D i Xi).map f).left ≫
          pullback.snd (D.map (𝟙 i)) Xi.hom ≫ ψ.left := hf
      _ = pullback.snd (D.map j.hom) Xi.hom ≫ ψ.left := by
        simpa only [Category.assoc, baseChangeDiagram_obj_left, Over.mk_hom] using
          congrArg (fun k ↦ k ≫ ψ.left) hp
  refine ⟨j.left, j.hom, ?_⟩
  apply pullbackHom_ext (D.map j.hom) Xi Yi
  have h := congrArg
    (fun α ↦ (pullbackSymmetry Xi.hom (D.map j.hom)).hom ≫ α) hstage
  have hfinal : pullback.fst Xi.hom (D.map j.hom) ≫ φ.left =
      pullback.fst Xi.hom (D.map j.hom) ≫ ψ.left := by
    simpa [Category.assoc] using h
  exact (pullback_map_fst (D.map j.hom) φ).trans
    (hfinal.trans (pullback_map_fst (D.map j.hom) ψ).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Stage morphism descent with the specified canonical pullback comparison over an arbitrary base. Only the source is required to be qcqs; the target structure morphism is merely locally finitely presented. -/
theorem exists_hom_stage_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    (i : I) (Xi Yi : Over (D.obj i))
    [CompactSpace Xi.left] [QuasiSeparatedSpace Xi.left]
    [LocallyOfFinitePresentation Yi.hom]
    (φ : (Over.pullback (c.π.app i)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Yi) :
    ∃ (i' : I) (f : i' ⟶ i)
      (hcomp : c.π.app i' ≫ D.map f = c.π.app i)
      (φi' : (Over.pullback (D.map f)).obj Xi ⟶
        (Over.pullback (D.map f)).obj Yi),
      (Over.pullbackComp (c.π.app i') (D.map f)).hom.app Xi ≫
          (Over.pullback (c.π.app i')).map φi' ≫
        (Over.pullbackComp (c.π.app i') (D.map f)).inv.app Yi =
        eqToHom (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Xi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map f)
            (c.π.app i) hcomp)) ≫
          φ ≫
        eqToHom (Eq.symm (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Yi)
          (Over.pullback.congr_simp (c.π.app i' ≫ D.map f)
            (c.π.app i) hcomp))) := by
  obtain ⟨j, g, hbase, hlimit⟩ := exists_hom_to_stageTarget_of_qcqs_source D c hc i Xi Yi φ
  let f := D.map j.hom
  let p := c.π.app j.left
  have hcomp : p ≫ f = c.π.app i := c.w j.hom
  let σ := (pullbackSymmetry Xi.hom f).hom
  let gj : (Over.pullback f).obj Xi ⟶ (Over.pullback f).obj Yi :=
    Over.homMk (pullback.lift (σ ≫ g) (pullback.snd Xi.hom f) (by
      calc
        (σ ≫ g) ≫ Yi.hom = σ ≫ pullback.snd f Xi.hom ≫ Xi.hom := by
          simpa [f, Category.assoc] using congrArg (fun k ↦ σ ≫ k) hbase
        _ = pullback.fst Xi.hom f ≫ Xi.hom := by simp [σ]
        _ = pullback.snd Xi.hom f ≫ f := pullback.condition))
  let eX : (Over.pullback (p ≫ f)).obj Xi ⟶ (Over.pullback (c.π.app i)).obj Xi :=
    eqToHom (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Xi)
      (Over.pullback.congr_simp _ _ hcomp))
  let eY : (Over.pullback (c.π.app i)).obj Yi ⟶ (Over.pullback (p ≫ f)).obj Yi :=
    eqToHom (Eq.symm (congrArg (fun F : Over (D.obj i) ⥤ Over c.pt ↦ F.obj Yi)
      (Over.pullback.congr_simp _ _ hcomp)))
  have hproj :
      ((Over.pullbackComp p f).hom.app Xi).left ≫
          pullback.fst (pullback.snd Xi.hom f) p ≫ σ =
        eX.left ≫ (pullbackSymmetry Xi.hom (c.π.app i)).hom ≫
          ((baseChangeCone D i Xi c).π.app j).left := by
    apply pullback.hom_ext
    · simp [eX, σ, f, p, Category.assoc, pullback.condition]
      simpa [eX, f, p] using
        congrArg (fun k ↦ k ≫ p) (pullback_congr_snd hcomp Xi).symm
    · simp [eX, σ, f, p, Category.assoc]
      simpa [eX, f, p] using (pullback_congr_fst hcomp Xi).symm
  refine ⟨j.left, j.hom, hcomp, gj, ?_⟩
  apply pullbackHom_ext (p ≫ f) Xi Yi
  simp only [Over.comp_left, Category.assoc]
  change ((Over.pullbackComp p f).hom.app Xi).left ≫
      ((Over.pullback p).map gj).left ≫ ((Over.pullbackComp p f).inv.app Yi).left ≫
        pullback.fst Yi.hom (p ≫ f) =
    eX.left ≫ φ.left ≫ eY.left ≫ pullback.fst Yi.hom (p ≫ f)
  calc
    _ = (((Over.pullbackComp p f).hom.app Xi).left ≫
        pullback.fst (pullback.snd Xi.hom f) p ≫ σ) ≫ g := by
      rw [pullbackComp_inv_fst p f Yi]
      simp [gj, Category.assoc]
    _ = (eX.left ≫ (pullbackSymmetry Xi.hom (c.π.app i)).hom ≫
        ((baseChangeCone D i Xi c).π.app j).left) ≫ g := by rw [hproj]
    _ = eX.left ≫ φ.left ≫ pullback.fst Yi.hom (c.π.app i) := by
      rw [Category.assoc, Category.assoc, hlimit]
      simp only [pullbackSymmetry_hom_swap_assoc]
    _ = eX.left ≫ φ.left ≫ eY.left ≫ pullback.fst Yi.hom (p ≫ f) := by
      simpa [eY, Category.assoc] using
        congrArg (fun k ↦ eX.left ≫ φ.left ≫ k) (pullback_congr_fst hcomp.symm Yi).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many limit morphisms descend at one common stage over an arbitrary base, retaining the specified cone projection equations. -/
theorem exists_hom_to_stageTarget_finite_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    [∀ a, CompactSpace (X a).left] [∀ a, QuasiSeparatedSpace (X a).left]
    [∀ a, LocallyOfFinitePresentation (Y a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (X a) ⟶
      (Over.pullback (c.π.app i)).obj (Y a)) :
    ∃ (j : Over i)
      (g : ∀ a, ((baseChangeDiagram D i (X a)).obj j).left ⟶ (Y a).left), ∀ a,
      g a ≫ (Y a).hom = ((baseChangeDiagram D i (X a)).obj j).hom ≫ (X a).hom ∧
        ((baseChangeCone D i (X a) c).π.app j).left ≫ g a =
          (pullbackSymmetry (c.π.app i) (X a).hom).hom ≫
            (φ a).left ≫ pullback.fst (Y a).hom (c.π.app i) := by
  classical
  choose j g hg hlim using fun a ↦ exists_hom_to_stageTarget_of_qcqs_source D c hc i (X a) (Y a) (φ a)
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  refine ⟨k, fun a ↦ ((baseChangeDiagram D i (X a)).map (f a)).left ≫ g a,
    fun a ↦ ⟨?_, ?_⟩⟩
  · rw [Category.assoc, hg a, ← Category.assoc, Over.w]
  · rw [← Category.assoc]
    have hw := congrArg (fun z ↦ z.left) ((baseChangeCone D i (X a) c).w (f a))
    change ((baseChangeCone D i (X a) c).π.app k).left ≫
      ((baseChangeDiagram D i (X a)).map (f a)).left =
        ((baseChangeCone D i (X a) c).π.app (j a)).left at hw
    rw [hw, hlim a]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many equalities descend simultaneously over an arbitrary base. Only the sources are qcqs and targets locally of finite type. -/
theorem exists_eq_stage_finite_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j j' : I} (f : j ⟶ j'), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    [∀ a, CompactSpace (X a).left] [∀ a, QuasiSeparatedSpace (X a).left]
    [∀ a, LocallyOfFiniteType (Y a).hom]
    (φ ψ : ∀ a, X a ⟶ Y a)
    (hφψ : ∀ a, (Over.pullback (c.π.app i)).map (φ a) =
      (Over.pullback (c.π.app i)).map (ψ a)) :
    ∃ (j : I) (f : j ⟶ i), ∀ a,
      (Over.pullback (D.map f)).map (φ a) =
        (Over.pullback (D.map f)).map (ψ a) := by
  classical
  choose j hj heq using fun a ↦ exists_eq_stage_of_qcqs_source D c hc i (X a) (Y a)
    (φ a) (ψ a) (hφψ a)
  obtain ⟨k, f, g, hg⟩ := IsCofiltered.wideCospan hj
  refine ⟨k, f, fun a ↦ ?_⟩
  have h := pullback_map_eq_of_comp (D.map (g a)) (D.map (hj a))
    (φ a) (ψ a) (heq a)
  have hcomp : D.map (g a) ≫ D.map (hj a) = D.map f :=
    (D.map_comp _ _).symm.trans (congrArg (fun z ↦ D.map z) (hg a))
  rw [hcomp] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of morphisms descends at one common stage with its canonical
limit comparisons. The base is arbitrary, the sources are qcqs, and the target
structure maps are only locally of finite presentation. -/
theorem exists_hom_stage_finite_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    [∀ a, CompactSpace (X a).left] [∀ a, QuasiSeparatedSpace (X a).left]
    [∀ a, LocallyOfFinitePresentation (Y a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (X a) ⟶
      (Over.pullback (c.π.app i)).obj (Y a)) :
    ∃ (j : I) (f : j ⟶ i)
      (ψ : ∀ a, (Over.pullback (D.map f)).obj (X a) ⟶
        (Over.pullback (D.map f)).obj (Y a)),
      ∀ a, (Over.pullback (c.π.app j)).map (ψ a) ≫
          (limitPullbackComparisonIso D c f (Y a)).hom =
        (limitPullbackComparisonIso D c f (X a)).hom ≫ φ a := by
  classical
  choose j f hcomp ψ hψ using fun a ↦
    exists_hom_stage_of_qcqs_source D c hc i (X a) (Y a) (φ a)
  obtain ⟨k, g, t, ht⟩ := IsCofiltered.wideCospan f
  let e (a : ι) (Z : Over (D.obj i)) :
      (Over.pullback (D.map g)).obj Z ≅
        (Over.pullback (D.map (t a))).obj ((Over.pullback (D.map (f a))).obj Z) :=
    pullbackCongrIso _ _ ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z ≪≫
      (Over.pullbackComp (D.map (t a)) (D.map (f a))).app Z
  let χ (a : ι) := (e a (X a)).hom ≫
    (Over.pullback (D.map (t a))).map (ψ a) ≫ (e a (Y a)).inv
  refine ⟨k, g, χ, fun a ↦ ?_⟩
  let P := Over.pullback (D.map (f a))
  let Q := Over.pullback (c.π.app (j a))
  have hψ' : Q.map (ψ a) ≫ (limitPullbackComparisonIso D c (f a) (Y a)).hom =
      (limitPullbackComparisonIso D c (f a) (X a)).hom ≫ φ a := by
    apply (cancel_epi ((Over.pullbackComp (c.π.app (j a)) (D.map (f a))).hom.app
      (X a))).mp
    have h := congrArg (fun z ↦ z ≫ (pullbackCongrIso _ _ (c.w (f a)) (Y a)).hom)
      (hψ a)
    simpa [Q, limitPullbackComparisonIso, pullbackCongrIso, Category.assoc] using h
  have he' (Z : Over (D.obj i)) :
      (e a Z).hom.left ≫ pullback.fst (P.obj Z).hom (D.map (t a)) ≫
          pullback.fst Z.hom (D.map (f a)) = pullback.fst Z.hom (D.map g) := by
    calc
      _ = (pullbackCongrIso _ _
          ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z).hom.left ≫
            pullback.fst Z.hom (D.map (t a) ≫ D.map (f a)) := by
        exact congrArg (fun z ↦ (pullbackCongrIso _ _
          ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z).hom.left ≫ z)
          (pullbackComp_hom_fst_fst (D.map (t a)) (D.map (f a)) Z)
      _ = _ := pullback_congr_fst
        ((congrArg D.map (ht a)).symm.trans (D.map_comp _ _)) Z
  have he (Z : Over (D.obj i)) :
      (Over.pullback (c.π.app k)).map (e a Z).hom ≫
          (limitPullbackComparisonIso D c (t a) (P.obj Z)).hom ≫
          (limitPullbackComparisonIso D c (f a) Z).hom =
        (limitPullbackComparisonIso D c g Z).hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · dsimp only [P]
      simp only [Over.comp_left, Category.assoc, limitPullbackComparisonIso_hom_fst,
        limitPullbackComparisonIso_hom_fst_assoc, pullback_map_fst_assoc]
      exact congrArg (fun z ↦
        pullback.fst ((Over.pullback (D.map g)).obj Z).hom (c.π.app k) ≫ z) (he' Z)
    · exact (Over.w _).trans (Over.w _).symm
  have hnat := limitPullbackComparisonIso_naturality D c (t a) (ψ a)
  dsimp only [χ]
  rw [Functor.map_comp, Functor.map_comp]
  rw [← he (Y a)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hnat, hψ']
  simpa only [Category.assoc] using
    congrArg (fun z ↦ z ≫ φ a) (he (X a))

end AlgebraicGeometry.Scheme.Limit.FinitePresentation
