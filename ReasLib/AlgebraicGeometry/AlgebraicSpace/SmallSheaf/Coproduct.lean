module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct

/-!
# Maps from algebraic-space coproducts to small fppf sheaves

Maps from the summands of a small family to an fppf sheaf extend by amalgamating
sections over the open-and-closed pieces of a coproduct section.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {I : Type v} {S : Scheme.{u}} [Small.{u} I]

/-- The morphism `toSmallSheaf (coproduct G) ⟶ P` induced by a family of morphisms from the
summands into a sheaf. -/
def coproductToSmallSheafDesc {G : I → AlgebraicSpace S}
    {P : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (p : ∀ i, toSmallSheaf (G i) ⟶ P) :
    toSmallSheaf (coproduct G) ⟶ P :=
  ObjectProperty.homMk
    { app T := ↾fun s ↦
        (P.property.amalgamateOfArrows
            (fun i : Shrink.{u} I ↦ Over.homMk (s.piece i).ι rfl)
            (CoproductSection.ofArrows_mem s)
            (fun i ↦ ↾fun (_ : PUnit.{u + 1}) ↦
              (p ((equivShrink.{u} I).symm i)).hom.app
                (op (Over.mk ((s.piece i).ι ≫ (unop T).hom)))
                (s.summandSection i))
            sorry)
          PUnit.unit
      naturality := sorry }

/-- On each actual clopen piece, the glued map is the specified map from its summand. -/
@[simp]
theorem coproductToSmallSheafDesc_map {G : I → AlgebraicSpace S}
    {P : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (p : ∀ i, toSmallSheaf (G i) ⟶ P) {T : Over S}
    (s : CoproductSection G T) (i : Shrink.{u} I) :
    P.obj.map (Over.homMk (s.piece i).ι rfl :
        Over.mk ((s.piece i).ι ≫ T.hom) ⟶ T).op
      ((coproductToSmallSheafDesc p).hom.app (op T) s) =
      (p ((equivShrink.{u} I).symm i)).hom.app _ (s.summandSection i) := by
  dsimp only [coproductToSmallSheafDesc, ObjectProperty.homMk]
  simp only [TypeCat.ofHom_apply]
  rw [← types_comp_apply, Presheaf.IsSheaf.amalgamateOfArrows_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Gluing a section supported on one summand recovers its prescribed image. -/
@[simp]
theorem coproductToSmallSheafDesc_single {G : I → AlgebraicSpace S}
    {P : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (p : ∀ i, toSmallSheaf (G i) ⟶ P) (T : Over S) (i : I)
    (x : (G i).functorOfPoints.obj (op T)) :
    (coproductToSmallSheafDesc p).hom.app (op T) (CoproductSection.single G T i x) =
      (p i).hom.app (op T) x := by
  classical
  let a : Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom) ⟶ T :=
    Over.homMk (⊤ : T.left.Opens).ι rfl
  let b : T ⟶ Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom) :=
    Over.homMk T.left.topIso.inv (by
      change T.left.topIso.inv ≫ ((⊤ : T.left.Opens).ι ≫ T.hom) = T.hom
      rw [← Category.assoc]
      change (T.left.topIso.inv ≫ T.left.topIso.hom) ≫ T.hom = T.hom
      rw [T.left.topIso.inv_hom_id, Category.id_comp])
  have hba : b ≫ a = 𝟙 T := by
    ext : 1
    exact T.left.topIso.inv_hom_id
  let z := (coproductToSmallSheafDesc p).hom.app (op T) (CoproductSection.single G T i x)
  -- Eliminate the index and open transports before applying naturality.
  have aux (k : I) (U : T.left.Opens) (hk : k = i) (hU : U = ⊤)
      (h : P.obj.map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ T.hom) ⟶ T).op z =
        (p k).hom.app _
          (Eq.mp (congrArg (fun V : T.left.Opens ↦
              (G k).functorOfPoints.obj (op (Over.mk (V.ι ≫ T.hom)))) hU.symm)
            (Eq.mp (congrArg (fun j : I ↦
                (G j).functorOfPoints.obj (op (Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom))))
              hk.symm) ((G i).functorOfPoints.map a.op x)))) :
      z = (p i).hom.app (op T) x := by
    subst k
    subst U
    change P.obj.map a.op z = (p i).hom.app _ ((G i).functorOfPoints.map a.op x) at h
    have he := h.trans ((p i).hom.naturality_apply a.op x)
    have he' := congrArg (P.obj.map b.op) he
    simpa only [← Functor.map_comp_apply, ← op_comp, hba,
      op_id, P.obj.map_id, types_id_apply] using he'
  apply aux ((equivShrink.{u} I).symm ((equivShrink.{u} I) i))
    ((CoproductSection.single G T i x).piece ((equivShrink.{u} I) i))
    ((equivShrink.{u} I).symm_apply_apply i) (by
      change (if (equivShrink.{u} I) i = (equivShrink.{u} I) i then ⊤ else ⊥) = ⊤
      exact if_pos rfl)
  have h := coproductToSmallSheafDesc_map p (CoproductSection.single G T i x) (equivShrink.{u} I i)
  simpa only [CoproductSection.single, dif_pos rfl, dif_pos trivial, z, a] using h

/-- Postcomposing a coproduct inclusion with `coproductToSmallSheafDesc p` recovers `p`. -/
theorem coproductToSmallSheafDesc_comp {G : I → AlgebraicSpace S}
    {P : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (p : ∀ i, toSmallSheaf (G i) ⟶ P) (i : I) :
    toSmallSheafMap (coproductι G i) ≫ coproductToSmallSheafDesc p = p i := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext T
  ext x
  exact coproductToSmallSheafDesc_single p T.unop i x

/-- A map out of the actual small sheaf coproduct is determined by its composites
with the specified inclusions. -/
theorem coproductToSmallSheafDesc_unique {G : I → AlgebraicSpace S}
    {P : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (p : ∀ i, toSmallSheaf (G i) ⟶ P)
    (g : toSmallSheaf (coproduct G) ⟶ P)
    (hg : ∀ i, toSmallSheafMap (coproductι G i) ≫ g = p i) :
    g = coproductToSmallSheafDesc p := by
  obtain ⟨q, hq, huniq⟩ := coproductSheaf_universal G P.obj P.property (fun i ↦ (p i).hom)
  apply ObjectProperty.hom_ext
  exact (huniq g.hom (fun i ↦ congrArg (fun k ↦ k.hom) (hg i))).trans
    (huniq (coproductToSmallSheafDesc p).hom
      (fun i ↦ congrArg (fun k ↦ k.hom) (coproductToSmallSheafDesc_comp p i))).symm

/-- Gluing the coproduct inclusions gives the identity of the actual coproduct sheaf. -/
@[simp]
theorem coproductToSmallSheafDesc_ι (G : I → AlgebraicSpace S) :
    coproductToSmallSheafDesc (fun i ↦ toSmallSheafMap (coproductι G i)) =
      𝟙 (toSmallSheaf (coproduct G)) := by
  symm
  apply coproductToSmallSheafDesc_unique
  intro i
  exact Category.comp_id _

/-- Restricting an actual coproduct section to its clopen piece gives the image of
that piece's specified summand section under the canonical inclusion. -/
theorem CoproductSection.toSmallSheaf_restrict {G : I → AlgebraicSpace S}
    {T : Over S} (s : CoproductSection G T) (i : Shrink.{u} I) :
    (toSmallSheaf (coproduct G)).obj.map
        (Over.homMk (s.piece i).ι rfl : Over.mk ((s.piece i).ι ≫ T.hom) ⟶ T).op s =
      (toSmallSheafMap (coproductι G ((equivShrink.{u} I).symm i))).hom.app _
        (s.summandSection i) := by
  have h := coproductToSmallSheafDesc_map
    (fun j ↦ toSmallSheafMap (coproductι G j)) s i
  rw [coproductToSmallSheafDesc_ι] at h
  exact h

/-- Sections of the actual coproduct sheaf locally come from a component. The
witness is the section's existing clopen partition, including its empty pieces. -/
theorem toSmallSheaf_coproduct_locally_from_summand (G : I → AlgebraicSpace S)
    {T : Over S} (s : (toSmallSheaf (coproduct G)).obj.obj (op T)) :
    ∃ (U : Shrink.{u} I → Over S) (f : ∀ j, U j ⟶ T),
      Sieve.ofArrows U f ∈ (Scheme.fppfTopology.over S) T ∧
        ∀ j, ∃ (i : I) (x : (toSmallSheaf (G i)).obj.obj (op (U j))),
          (toSmallSheafMap (coproductι G i)).hom.app _ x =
            (toSmallSheaf (coproduct G)).obj.map (f j).op s := by
  change CoproductSection G T at s
  refine ⟨(fun j ↦ Over.mk ((s.piece j).ι ≫ T.hom)),
    (fun j ↦ Over.homMk (s.piece j).ι rfl), s.ofArrows_mem, ?_⟩
  intro j
  exact ⟨(equivShrink.{u} I).symm j, s.summandSection j,
    (s.toSmallSheaf_restrict j).symm⟩

end AlgebraicGeometry.AlgebraicSpace
