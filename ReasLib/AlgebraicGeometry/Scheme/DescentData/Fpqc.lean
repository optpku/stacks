module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc

/-!
# Fpqc descent data for schemes

The canonical functor from schemes over a base scheme to descent data for an fpqc covering
family is fully faithful.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

set_option allowUnsafeReducibility true
attribute [local reducible] overPseudofunctor ofObj Over.pullback
set_option allowUnsafeReducibility false

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}

private theorem mapComp'_hom_fst {T Y : Scheme.{u}} (a : T ⟶ Y) (b : Y ⟶ S)
    (q : T ⟶ S) (h : a ≫ b = q) (V : Over S) :
    (((overPseudofunctor.mapComp' b.op.toLoc a.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp, h])).hom.toNatTrans.app V).left) ≫
        pullback.fst (pullback.snd V.hom b) a ≫ pullback.fst V.hom b =
      pullback.fst V.hom q := by
  subst q
  change ((Over.pullbackComp a b).hom.app V).left ≫ _ = _
  exact coproduct_pullbackComp_hom_fst a b V

private theorem mapComp'_inv_fst {T Y : Scheme.{u}} (a : T ⟶ Y) (b : Y ⟶ S)
    (q : T ⟶ S) (h : a ≫ b = q) (V : Over S) :
    (((overPseudofunctor.mapComp' b.op.toLoc a.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp, h])).inv.toNatTrans.app V).left) ≫
        pullback.fst V.hom q =
      pullback.fst (pullback.snd V.hom b) a ≫ pullback.fst V.hom b := by
  subst q
  change ((Over.pullbackComp a b).inv.app V).left ≫ _ = _
  exact coproduct_pullbackComp_inv_fst a b V

/-- The canonical overlap comparison preserves the projection to the original scheme. -/
@[reassoc] theorem ofObj_hom_fst {I : Type v} (X : I → Scheme.{u})
    (f : ∀ i, X i ⟶ S) (V : Over S) {T : Scheme.{u}} (q : T ⟶ S)
    {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((ofObj X f V).hom q a b ha hb).left ≫
        pullback.fst (pullback.snd V.hom (f j)) b ≫ pullback.fst V.hom (f j) =
      pullback.fst (pullback.snd V.hom (f i)) a ≫ pullback.fst V.hom (f i) := by
  dsimp only [ofObj, Pseudofunctor.toDescentData_obj, Pseudofunctor.DescentData.ofObj_hom,
    Over.comp_left]
  change (((overPseudofunctor.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc _).inv.toNatTrans.app V).left ≫
    ((overPseudofunctor.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc _).hom.toNatTrans.app V).left) ≫ _ = _
  rw [Category.assoc, mapComp'_hom_fst b (f j) q hb, mapComp'_inv_fst a (f i) q ha]

/-- The pullbacks of an fpqc covering family form an effective epimorphic family.
This uses the proved subcanonicality of the fpqc topology. -/
theorem effectiveEpiFamily_pullback (h𝒰 : Scheme.FpqcCovering 𝒰.obj) (V : Over S) :
    EffectiveEpiFamily (fun i : 𝒰.index ↦ pullback V.hom (𝒰.obj i).hom)
      (fun i ↦ pullback.fst V.hom (𝒰.obj i).hom) := by
  apply (Sieve.effectiveEpimorphic_family _ _).mp
  rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro W
  apply (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fpqcTopology) (yoneda.obj W)).isSheafFor
  apply Precoverage.generate_mem_toGrothendieck
  exact Precoverage.mem_coverings_of_isPullback (fun i ↦ (𝒰.obj i).hom) h𝒰 V.hom
    (fun i ↦ pullback.fst V.hom (𝒰.obj i).hom)
    (fun i ↦ pullback.snd V.hom (𝒰.obj i).hom)
    (fun i ↦ IsPullback.of_hasPullback V.hom (𝒰.obj i).hom)

set_option maxHeartbeats 800000 in
/-- Compatibility of a morphism of canonical descent data on generalized points of the cover. -/
theorem ofObj_hom_compatible {V W : Over S}
    (ψ : ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left)
        (fun i ↦ (𝒰.obj i).hom) V ⟶
      ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) W)
    {T : Scheme.{u}} (i j : 𝒰.index)
    (g : T ⟶ pullback V.hom (𝒰.obj i).hom)
    (h : T ⟶ pullback V.hom (𝒰.obj j).hom)
    (e : g ≫ pullback.fst _ _ = h ≫ pullback.fst _ _) :
    g ≫ (ψ.hom i).left ≫ pullback.fst W.hom (𝒰.obj i).hom =
      h ≫ (ψ.hom j).left ≫ pullback.fst W.hom (𝒰.obj j).hom := by
  let a := g ≫ pullback.snd V.hom (𝒰.obj i).hom
  let b := h ≫ pullback.snd V.hom (𝒰.obj j).hom
  let q := g ≫ pullback.fst V.hom (𝒰.obj i).hom ≫ V.hom
  have ha : a ≫ (𝒰.obj i).hom = q := by simp [a, q, pullback.condition]
  have hb : b ≫ (𝒰.obj j).hom = q := by
    dsimp [b, q]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← e]
    simp [Category.assoc, pullback.condition]
  let l : T ⟶ pullback (pullback.snd V.hom (𝒰.obj i).hom) a :=
    pullback.lift g (𝟙 T) (by simp [a])
  let r : T ⟶ pullback (pullback.snd V.hom (𝒰.obj j).hom) b :=
    pullback.lift h (𝟙 T) (by simp [b])
  let c : (Over.pullback a).obj ((Over.pullback (𝒰.obj i).hom).obj V) ⟶
      (Over.pullback b).obj ((Over.pullback (𝒰.obj j).hom).obj V) :=
    (ofObj (fun k : 𝒰.index ↦ (𝒰.obj k).left)
      (fun k ↦ (𝒰.obj k).hom) V).hom q a b ha hb
  have hcbase : c.left ≫ pullback.snd (pullback.snd V.hom (𝒰.obj j).hom) b =
      pullback.snd (pullback.snd V.hom (𝒰.obj i).hom) a := Over.w c
  have hcproj : c.left ≫ pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫
      pullback.fst V.hom (𝒰.obj j).hom =
      pullback.fst (pullback.snd V.hom (𝒰.obj i).hom) a ≫ pullback.fst V.hom (𝒰.obj i).hom :=
    ofObj_hom_fst (fun k : 𝒰.index ↦ (𝒰.obj k).left)
      (fun k ↦ (𝒰.obj k).hom) V q a b ha hb
  have hlr : l ≫ c.left = r := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        change l ≫ c.left ≫ pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫
            pullback.fst V.hom (𝒰.obj j).hom =
          r ≫ pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫
            pullback.fst V.hom (𝒰.obj j).hom
        rw [hcproj]
        simpa only [l, r, pullback.lift_fst_assoc] using e
      · simp only [Category.assoc]
        change l ≫ c.left ≫ pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫
            pullback.snd V.hom (𝒰.obj j).hom =
          r ≫ pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫
            pullback.snd V.hom (𝒰.obj j).hom
        rw [pullback.condition, reassoc_of% hcbase]
        simp only [l, r, pullback.lift_snd_assoc]
    · change (l ≫ c.left) ≫ pullback.snd (pullback.snd V.hom (𝒰.obj j).hom) b =
        r ≫ pullback.snd (pullback.snd V.hom (𝒰.obj j).hom) b
      rw [Category.assoc, hcbase]
      simp only [l, r, pullback.lift_snd]
  have hc := congrArg (fun k ↦ l ≫ k.left ≫
      pullback.fst (pullback.snd W.hom (𝒰.obj j).hom) b ≫
      pullback.fst W.hom (𝒰.obj j).hom) (ψ.comm q a b ha hb)
  change l ≫ (((Over.pullback a).map (ψ.hom i)).left ≫
      ((ofObj _ _ W).hom q a b ha hb).left) ≫ _ =
    l ≫ (c.left ≫ ((Over.pullback b).map (ψ.hom j)).left) ≫ _ at hc
  simp only [Category.assoc] at hc
  rw [ofObj_hom_fst, ← Category.assoc l c.left, hlr] at hc
  have hmapa : ((Over.pullback a).map (ψ.hom i)).left ≫
      pullback.fst (pullback.snd W.hom (𝒰.obj i).hom) a =
      pullback.fst (pullback.snd V.hom (𝒰.obj i).hom) a ≫ (ψ.hom i).left := by
    exact pullback.lift_fst _ _ _
  have hmapb : ((Over.pullback b).map (ψ.hom j)).left ≫
      pullback.fst (pullback.snd W.hom (𝒰.obj j).hom) b =
      pullback.fst (pullback.snd V.hom (𝒰.obj j).hom) b ≫ (ψ.hom j).left := by
    exact pullback.lift_fst _ _ _
  rw [reassoc_of% hmapa, reassoc_of% hmapb] at hc
  simpa only [l, r, pullback.lift_fst_assoc] using hc

/-- Descend a compatible family of morphisms by the effective epimorphic pullback cover.
The selected `EffectiveEpiFamilyStruct` comes from `effectiveEpiFamily_pullback`,
using mathlib's proved fpqc subcanonicality. Its existence is independent of `ψ`
and of the compatibility proof. The resulting morphism is characterized by
`descendHom_fac` and `descendHom_unique`. -/
noncomputable def descendHom (h𝒰 : Scheme.FpqcCovering 𝒰.obj) {V W : Over S}
    (ψ : ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left)
        (fun i ↦ (𝒰.obj i).hom) V ⟶
      ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) W) : V ⟶ W := by
  letI := effectiveEpiFamily_pullback h𝒰 V
  let m : V.left ⟶ W.left := EffectiveEpiFamily.desc _
    (fun i : 𝒰.index ↦ pullback.fst V.hom (𝒰.obj i).hom)
    (fun i ↦ (ψ.hom i).left ≫ pullback.fst W.hom (𝒰.obj i).hom)
    (fun i j g h e ↦ ofObj_hom_compatible ψ i j g h e)
  refine Over.homMk m ?_
  apply EffectiveEpiFamily.hom_ext _
    (fun i : 𝒰.index ↦ pullback.fst V.hom (𝒰.obj i).hom)
  intro i
  rw [← Category.assoc]
  dsimp only [m]
  rw [EffectiveEpiFamily.fac (fun i : 𝒰.index ↦ pullback V.hom (𝒰.obj i).hom)
    (fun i ↦ pullback.fst V.hom (𝒰.obj i).hom)]
  rw [Category.assoc, pullback.condition]
  have hw : (ψ.hom i).left ≫ pullback.snd W.hom (𝒰.obj i).hom =
      pullback.snd V.hom (𝒰.obj i).hom := Over.w (ψ.hom i)
  rw [← Category.assoc, hw, pullback.condition]

/-- The descended morphism recovers the supplied local morphism after projection. -/
@[reassoc] theorem descendHom_fac (h𝒰 : Scheme.FpqcCovering 𝒰.obj) {V W : Over S}
    (ψ : ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left)
        (fun i ↦ (𝒰.obj i).hom) V ⟶
      ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) W)
    (i : 𝒰.index) :
    pullback.fst V.hom (𝒰.obj i).hom ≫ (descendHom h𝒰 ψ).left =
      (ψ.hom i).left ≫ pullback.fst W.hom (𝒰.obj i).hom := by
  letI := effectiveEpiFamily_pullback h𝒰 V
  unfold descendHom
  exact EffectiveEpiFamily.fac
    (fun i : 𝒰.index ↦ pullback V.hom (𝒰.obj i).hom)
    (fun i ↦ pullback.fst V.hom (𝒰.obj i).hom)
    (fun i ↦ (ψ.hom i).left ≫ pullback.fst W.hom (𝒰.obj i).hom)
    (fun i j g h e ↦ ofObj_hom_compatible ψ i j g h e) i

/-- The local projection formula uniquely determines the descended morphism.
In particular the result is independent of the effective-epimorphism witness used
to amalgamate the local morphisms. -/
theorem descendHom_unique (h𝒰 : Scheme.FpqcCovering 𝒰.obj) {V W : Over S}
    (ψ : ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left)
        (fun i ↦ (𝒰.obj i).hom) V ⟶
      ofObj (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) W)
    (g : V ⟶ W)
    (hg : ∀ i, pullback.fst V.hom (𝒰.obj i).hom ≫ g.left =
      (ψ.hom i).left ≫ pullback.fst W.hom (𝒰.obj i).hom) :
    g = descendHom h𝒰 ψ := by
  apply Over.OverMorphism.ext
  letI := effectiveEpiFamily_pullback h𝒰 V
  apply EffectiveEpiFamily.hom_ext _
    (fun i : 𝒰.index ↦ pullback.fst V.hom (𝒰.obj i).hom)
  intro i
  rw [descendHom_fac]
  exact hg i

/-- Restriction from schemes over a base scheme to descent data for an fpqc covering family
is fully faithful. -/
theorem fullyFaithfulOfFpqcCover (h𝒰 : Scheme.FpqcCovering 𝒰.obj) :
    Nonempty (Scheme.overPseudofunctor.toDescentData
      (fun i : 𝒰.index ↦ (𝒰.obj i).hom)).FullyFaithful := by
  refine ⟨{ preimage := descendHom h𝒰, map_preimage := ?_, preimage_map := ?_ }⟩
  · intro V W ψ
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (pullback.lift
        (pullback.fst V.hom (𝒰.obj i).hom ≫ (descendHom h𝒰 ψ).left)
        (pullback.snd V.hom (𝒰.obj i).hom) _) ≫
          pullback.fst W.hom (𝒰.obj i).hom = _
      rw [pullback.lift_fst]
      exact descendHom_fac h𝒰 ψ i
    · change (pullback.lift
        (pullback.fst V.hom (𝒰.obj i).hom ≫ (descendHom h𝒰 ψ).left)
        (pullback.snd V.hom (𝒰.obj i).hom) _) ≫
          pullback.snd W.hom (𝒰.obj i).hom = _
      rw [pullback.lift_snd]
      exact (Over.w (ψ.hom i)).symm

  · intro V W g
    apply Over.OverMorphism.ext
    letI := effectiveEpiFamily_pullback h𝒰 V
    apply EffectiveEpiFamily.hom_ext _
      (fun i : 𝒰.index ↦ pullback.fst V.hom (𝒰.obj i).hom)
    intro i
    rw [descendHom_fac]
    exact pullback.lift_fst _ _ _


end AlgebraicGeometry.Scheme.DescentData

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

universe w t

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}
variable (φ : SemiRepresentableFamily.Over.Hom
  (SemiRepresentableFamily.Over.map (Over.map (𝟙 S)) 𝒰) 𝒱)

/-- Covers of the target components with specified lifts to source components.
Only the equality over the common base is required; the lifts need not lie over `φ`. -/
structure LocalCover (φ : SemiRepresentableFamily.Over.Hom
    (SemiRepresentableFamily.Over.map (Over.map (𝟙 S)) 𝒰) 𝒱) where
  cover : ∀ j : 𝒱.index, SemiRepresentableFamily.Over.{t} (𝒱.obj j).left
  index : ∀ j, (cover j).index → 𝒰.index
  lift : ∀ j k, ((cover j).obj k).left ⟶ (𝒰.obj (index j k)).left
  w : ∀ j k, lift j k ≫ (𝒰.obj (index j k)).hom =
    ((cover j).obj k).hom ≫ (𝒱.obj j).hom

variable {D E : DescentData (fun j ↦ (𝒱.obj j).left) (fun j ↦ (𝒱.obj j).hom)}

/-- Transport a local morphism to any test scheme over a target component, using the
specified source lift and the original descent comparisons in both directions. -/
noncomputable def localPreimage
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E)
    (j : 𝒱.index) {T : Scheme.{u}} (b : T ⟶ (𝒱.obj j).left)
    (i : 𝒰.index) (a : T ⟶ (𝒰.obj i).left)
    (h : a ≫ (𝒰.obj i).hom = b ≫ (𝒱.obj j).hom) :
    (Over.pullback b).obj (D.obj j) ⟶ (Over.pullback b).obj (E.obj j) :=
  D.hom (b ≫ (𝒱.obj j).hom) b (a ≫ (φ.f i).left) rfl
      (by rw [Category.assoc, SemiRepresentableFamily.Over.Hom.map_hom, Category.comp_id, h]) ≫
    (Over.pullbackComp a (φ.f i).left).hom.app (D.obj (φ.α i)) ≫
    (Over.pullback a).map (ψ.hom i) ≫
    (Over.pullbackComp a (φ.f i).left).inv.app (E.obj (φ.α i)) ≫
    E.hom (b ≫ (𝒱.obj j).hom) (a ≫ (φ.f i).left) b
      (by rw [Category.assoc, SemiRepresentableFamily.Over.Hom.map_hom, Category.comp_id, h]) rfl

variable (C : LocalCover.{u, v, w, t} φ)

/-- The transported morphisms commute with the canonical overlap comparisons.
This is the cocycle calculation for `ψ`, without any covering hypothesis. -/
theorem localPreimage_comm
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) (j : 𝒱.index)
    {T : Scheme.{u}} (q : T ⟶ (𝒱.obj j).left) {k l : (C.cover j).index}
    (a : T ⟶ ((C.cover j).obj k).left) (b : T ⟶ ((C.cover j).obj l).left)
    (ha : a ≫ ((C.cover j).obj k).hom = q)
    (hb : b ≫ ((C.cover j).obj l).hom = q) :
    (Over.pullback a).map (localPreimage φ ψ j ((C.cover j).obj k).hom
        (C.index j k) (C.lift j k) (C.w j k)) ≫
      (ofObj (fun k ↦ ((C.cover j).obj k).left)
        (fun k ↦ ((C.cover j).obj k).hom) (E.obj j)).hom q a b ha hb =
    (ofObj (fun k ↦ ((C.cover j).obj k).left)
        (fun k ↦ ((C.cover j).obj k).hom) (D.obj j)).hom q a b ha hb ≫
      (Over.pullback b).map (localPreimage φ ψ j ((C.cover j).obj l).hom
        (C.index j l) (C.lift j l) (C.w j l)) := sorry

/-- A morphism between the canonical descent data on one target component. -/
noncomputable def localDescentHom
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) (j : 𝒱.index) :
    ofObj (fun k ↦ ((C.cover j).obj k).left)
        (fun k ↦ ((C.cover j).obj k).hom) (D.obj j) ⟶
      ofObj (fun k ↦ ((C.cover j).obj k).left)
        (fun k ↦ ((C.cover j).obj k).hom) (E.obj j) where
  hom k := localPreimage φ ψ j ((C.cover j).obj k).hom
    (C.index j k) (C.lift j k) (C.w j k)
  comm T q k l a b ha hb := localPreimage_comm φ C ψ j q a b ha hb

variable (hC : ∀ j, Scheme.FpqcCovering (C.cover j).obj)

/-- Descend the transported morphisms using proved fpqc subcanonicality. -/
noncomputable def preimageComponent
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) (j : 𝒱.index) :
    D.obj j ⟶ E.obj j :=
  descendHom (hC j) (localDescentHom φ C ψ j)

/-- The local component formula for the descended morphism. -/
@[reassoc] theorem preimageComponent_fac
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E)
    (j : 𝒱.index) (k : (C.cover j).index) :
    pullback.fst (D.obj j).hom ((C.cover j).obj k).hom ≫
        (preimageComponent φ C hC ψ j).left =
      (localPreimage φ ψ j ((C.cover j).obj k).hom
        (C.index j k) (C.lift j k) (C.w j k)).left ≫
        pullback.fst (E.obj j).hom ((C.cover j).obj k).hom :=
  descendHom_fac (hC j) (localDescentHom φ C ψ j) k

/-- The descended components respect the original descent comparisons. -/
theorem preimageComponent_comm
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E)
    {T : Scheme.{u}} (q : T ⟶ S) {j l : 𝒱.index}
    (a : T ⟶ (𝒱.obj j).left) (b : T ⟶ (𝒱.obj l).left)
    (ha : a ≫ (𝒱.obj j).hom = q) (hb : b ≫ (𝒱.obj l).hom = q) :
    (Over.pullback a).map (preimageComponent φ C hC ψ j) ≫ E.hom q a b ha hb =
      D.hom q a b ha hb ≫ (Over.pullback b).map (preimageComponent φ C hC ψ l) := sorry

/-- An actual preimage morphism, assembled from the descended components. -/
noncomputable def preimageOfLocalCover
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) : D ⟶ E where
  hom j := preimageComponent φ C hC ψ j
  comm T q j l a b ha hb := preimageComponent_comm φ C hC ψ q a b ha hb

/-- Pullback recovers the supplied morphism. -/
theorem map_preimageOfLocalCover
    (ψ : (functorOfHom φ).obj D ⟶ (functorOfHom φ).obj E) :
    (functorOfHom φ).map (preimageOfLocalCover φ C hC ψ) = ψ := sorry

/-- Descending a pulled-back morphism recovers the original morphism. -/
theorem preimageOfLocalCover_map (ψ : D ⟶ E) :
    preimageOfLocalCover φ C hC ((functorOfHom φ).map ψ) = ψ := sorry

/-- Full faithfulness with its specified preimage operation, rather than a choice from a
`Nonempty FullyFaithful` proposition. -/
noncomputable def fullyFaithfulOfLocalCover : (functorOfHom φ).FullyFaithful where
  preimage := preimageOfLocalCover φ C hC
  map_preimage := map_preimageOfLocalCover φ C hC
  preimage_map := preimageOfLocalCover_map φ C hC

/-!
The inverse operation above also gives the transition isomorphisms needed when two
local effective charts are compared.  Keeping this as an explicit constructor is
useful in the gluing argument: the morphisms are produced by `preimageOfLocalCover`
itself, while the two inverse laws use only the already exposed recovery lemmas.
-/
noncomputable def preimageOfLocalCoverIso
    (e : (functorOfHom φ).obj D ≅ (functorOfHom φ).obj E) : D ≅ E where
  hom := preimageOfLocalCover φ C hC e.hom
  inv := preimageOfLocalCover φ C hC e.inv
  hom_inv_id := by
    apply (fullyFaithfulOfLocalCover φ C hC).map_injective
    change (functorOfHom φ).map
        (preimageOfLocalCover φ C hC e.hom ≫ preimageOfLocalCover φ C hC e.inv) =
      (functorOfHom φ).map (𝟙 D)
    rw [Functor.map_comp, map_preimageOfLocalCover, map_preimageOfLocalCover]
    simpa using e.hom_inv_id
  inv_hom_id := by
    apply (fullyFaithfulOfLocalCover φ C hC).map_injective
    change (functorOfHom φ).map
        (preimageOfLocalCover φ C hC e.inv ≫ preimageOfLocalCover φ C hC e.hom) =
      (functorOfHom φ).map (𝟙 E)
    rw [Functor.map_comp, map_preimageOfLocalCover, map_preimageOfLocalCover]
    simpa using e.inv_hom_id

/-- Pulling back an indexed fpqc cover gives an indexed fpqc cover. -/
theorem fpqcCovering_pullback {B : Scheme.{u}} {I : Type v} (U : I → Over B)
    (hU : Scheme.FpqcCovering U) {T : Scheme.{u}} (f : T ⟶ B) :
    Scheme.FpqcCovering (fun i ↦ Over.mk (pullback.fst f (U i).hom)) := by
  exact Precoverage.mem_coverings_of_isPullback (fun i ↦ (U i).hom) hU f
    (fun i ↦ pullback.fst f (U i).hom) (fun i ↦ pullback.snd f (U i).hom)
    (fun i ↦ IsPullback.of_hasPullback f (U i).hom)

/-- The base change of the source family to each target component, with the second
projection as the source lift. This works for every refinement of an fpqc source family. -/
noncomputable def baseChangeLocalCover : LocalCover.{u, v, w, v} φ where
  cover j := SemiRepresentableFamily.Over.ofArrows
    (fun i : 𝒰.index ↦ pullback (𝒱.obj j).hom (𝒰.obj i).hom)
    (fun i ↦ pullback.fst (𝒱.obj j).hom (𝒰.obj i).hom)
  index _ i := i
  lift j i := pullback.snd (𝒱.obj j).hom (𝒰.obj i).hom
  w j i := (pullback.condition (f := (𝒱.obj j).hom) (g := (𝒰.obj i).hom)).symm

/-- The component covers used by `baseChangeLocalCover` are fpqc. -/
theorem baseChangeLocalCover_fpqc (hU : Scheme.FpqcCovering 𝒰.obj) (j : 𝒱.index) :
    Scheme.FpqcCovering ((baseChangeLocalCover φ).cover j).obj :=
  fpqcCovering_pullback 𝒰.obj hU (𝒱.obj j).hom

end AlgebraicGeometry.Scheme.DescentData.Pullback
