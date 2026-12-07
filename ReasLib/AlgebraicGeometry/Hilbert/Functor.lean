module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange

/-!
# The Hilbert functor of finite locally free subschemes

This file defines the points and base-change maps of the Hilbert functor of
degree-`d` finite locally free closed subschemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Hilbert

variable {S : Scheme.{u}}

/-- The canonical map `X ×ₛ T' ⟶ X ×ₛ T` induced by a morphism `T' ⟶ T` over `S`. -/
def fiberMap (X : Over S) {T T' : Over S} (h : T' ⟶ T) :
    pullback X.hom T'.hom ⟶ pullback X.hom T.hom :=
  pullback.map X.hom T'.hom X.hom T.hom (𝟙 X.left) h.left (𝟙 S)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans h.w.symm)

/-- The map `fiberMap X h` commutes with the projections to `X`. -/
theorem fiberMap_fst (X : Over S) {T T' : Over S} (h : T' ⟶ T) :
    fiberMap X h ≫ pullback.fst X.hom T.hom = pullback.fst X.hom T'.hom := by
  simp only [fiberMap, pullback.map, pullback.lift_fst, Category.comp_id]

/-- The map `fiberMap X h` commutes with the projections to the varying base. -/
theorem fiberMap_snd (X : Over S) {T T' : Over S} (h : T' ⟶ T) :
    fiberMap X h ≫ pullback.snd X.hom T.hom =
      pullback.snd X.hom T'.hom ≫ h.left := by
  simp only [fiberMap, pullback.map, pullback.lift_snd]

/-- A degree-`d` Hilbert point of `X` over `T`: a closed subscheme of `X ×ₛ T`
whose structure morphism to `T` is finite locally free of rank `d`. -/
structure Point.{v} {S : Scheme.{v}} (X : Over S) (d : ℕ) (T : Over S) : Type v where
  /-- The ideal sheaf defining the closed subscheme of `X ×ₛ T`. -/
  ideal : (pullback X.hom T.hom).IdealSheafData
  /-- The closed subscheme is finite locally free of rank `d` over `T`. -/
  finiteLocallyFree : IsFiniteLocallyFreeOfRank
    (ideal.subschemeι ≫ pullback.snd X.hom T.hom) d

namespace Point

/-- Construct a Hilbert point from its ideal sheaf and finite-locally-free rank condition. -/
def ofIdeal (X : Over S) (d : ℕ) (T : Over S)
    (ideal : (pullback X.hom T.hom).IdealSheafData)
    (finiteLocallyFree : IsFiniteLocallyFreeOfRank
      (ideal.subschemeι ≫ pullback.snd X.hom T.hom) d) : Point X d T where
  ideal := ideal
  finiteLocallyFree := finiteLocallyFree

/-- The structure morphism from the closed subscheme represented by a Hilbert point to `T`. -/
def structureMap {X T : Over S} {d : ℕ} (p : Point X d T) :
    p.ideal.subscheme ⟶ T.left :=
  p.ideal.subschemeι ≫ pullback.snd X.hom T.hom

/-- The structure morphism of a Hilbert point is its closed immersion followed by the
second projection. -/
theorem structureMap_def {X T : Over S} {d : ℕ} (p : Point X d T) :
    p.structureMap = p.ideal.subschemeι ≫ pullback.snd X.hom T.hom := rfl

/-- A Hilbert point represents a closed subscheme whose structure morphism is finite locally
free of the specified rank. -/
theorem spec {X T : Over S} {d : ℕ} (p : Point X d T) :
    IsClosedImmersion p.ideal.subschemeι ∧ IsFiniteLocallyFreeOfRank p.structureMap d := by
  exact ⟨inferInstance, p.finiteLocallyFree⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport fixed finite local rank across a cartesian square using affine module
base change. The comparison is used only to prove a property, without choosing new
scheme or module data. -/
private theorem finiteLocallyFreeOfRank_of_isPullback
    {Z Z' T T' : Scheme.{u}} (g' : Z' ⟶ Z) (f' : Z' ⟶ T')
    (f : Z ⟶ T) (g : T' ⟶ T) (sq : IsPullback g' f' f g)
    (d : ℕ) (hf : IsFiniteLocallyFreeOfRank f d) :
    IsFiniteLocallyFreeOfRank f' d := by
  letI := hf
  letI : IsAffineHom f' :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  letI := hf.pushforward_isFiniteLocallyFreeOfRank
  letI : Scheme.Modules.IsFiniteLocallyFreeOfRank (X := T') d
      ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Z.ringCatSheaf))) := by
    change Scheme.Modules.IsFiniteLocallyFreeOfRank d
      ((Scheme.Modules.pullback g).obj f.pushforwardStructureModule)
    exact Scheme.Modules.pullback_isFiniteLocallyFreeOfRank g _ d
  let F := TopologicalSpace.Opens.map g'.base
  letI : PreservesLimit (Functor.empty.{0} Z.Opens) F :=
    preservesLimit_of_preserves_limit_cone (isTerminalTop (α := Z.Opens))
      ((isLimitMapConeEmptyConeEquiv F ⊤).symm (isTerminalTop (α := Z'.Opens)))
  letI : (TopologicalSpace.Opens.map g'.base).Final := inferInstance
  letI : (SheafOfModules.pushforward.{u} g'.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g').isRightAdjoint
  obtain ⟨e⟩ := Scheme.affineBaseChange_pushforward_isomorphic g' f' f g sq
    (SheafOfModules.unit Z.ringCatSheaf)
  let eunit : (Scheme.Modules.pullback g').obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      SheafOfModules.unit Z'.ringCatSheaf :=
    @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit
      (S := Z.ringCatSheaf) (R := Z'.ringCatSheaf) g'.toRingCatSheafHom)
      (inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit
        (F := F) (S := Z.ringCatSheaf) (R := Z'.ringCatSheaf) g'.toRingCatSheafHom)))
  have hr : Scheme.Modules.IsFiniteLocallyFreeOfRank d f'.pushforwardStructureModule :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso (R := T'.ringCatSheaf)
      (e ≪≫ (Scheme.Modules.pushforward f').mapIso eunit)
  exact { toIsFiniteLocallyFree :=
    { toIsAffineHom := inferInstance, pushforward_isFiniteLocallyFree := hr.toIsFiniteLocallyFree }
          pushforward_isFiniteLocallyFreeOfRank := hr }

/-- Pullback preserves the finite-locally-free rank condition of a Hilbert point. -/
theorem pullback_finiteLocallyFree {X T T' : Over S} {d : ℕ} (p : Point X d T)
    (h : T' ⟶ T) :
    IsFiniteLocallyFreeOfRank
      ((p.ideal.comap (fiberMap X h)).subschemeι ≫ pullback.snd X.hom T'.hom) d := by
  let c := (p.ideal.comapIso (fiberMap X h)).hom ≫
    pullback.snd (fiberMap X h) p.ideal.subschemeι
  have hc : (p.ideal.comap (fiberMap X h)).subschemeι ≫ fiberMap X h =
      c ≫ p.ideal.subschemeι := by
    dsimp [c]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
  have sqclosed : IsPullback (p.ideal.comap (fiberMap X h)).subschemeι c
      (fiberMap X h) p.ideal.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ hc (by simp)
  have sqouter : IsPullback (pullback.fst X.hom T'.hom)
      (pullback.snd X.hom T'.hom) X.hom (h.left ≫ T.hom) := by
    simpa only [h.w] using (IsPullback.of_hasPullback X.hom T'.hom)
  have sqbase : IsPullback (fiberMap X h) (pullback.snd X.hom T'.hom)
      (pullback.snd X.hom T.hom) h.left := by
    convert sqouter.of_right' (IsPullback.of_hasPullback X.hom T.hom) using 1
    apply pullback.hom_ext
    · simp only [IsPullback.lift_fst, fiberMap_fst]
    · simp only [IsPullback.lift_snd, fiberMap_snd]
  exact finiteLocallyFreeOfRank_of_isPullback c _ p.structureMap h.left
    (sqclosed.flip.paste_vert sqbase) d p.finiteLocallyFree

/-- Pull a Hilbert point back along a morphism of schemes over the base. -/
def pullback {X T T' : Over S} {d : ℕ} (p : Point X d T) (h : T' ⟶ T) :
    Point X d T' where
  ideal := p.ideal.comap (fiberMap X h)
  finiteLocallyFree := pullback_finiteLocallyFree p h

/-- The ideal sheaf of a pulled-back Hilbert point is the comap along the canonical fiber map. -/
theorem pullback_ideal {X T T' : Over S} {d : ℕ} (p : Point X d T) (h : T' ⟶ T) :
    (p.pullback h).ideal = p.ideal.comap (fiberMap X h) := rfl

/-- Pulling a Hilbert point back along the identity morphism leaves it unchanged. -/
theorem pullback_id {X T : Over S} {d : ℕ} (p : Point X d T) :
    p.pullback (𝟙 T) = p := by
  have hmap : fiberMap X (𝟙 T) = 𝟙 _ := by
    apply CategoryTheory.Limits.pullback.hom_ext
    · simp [fiberMap]
    · simp [fiberMap]
  cases p
  simp only [pullback, hmap, Scheme.IdealSheafData.comap_id]

/-- Pullback of Hilbert points is compatible with composition. -/
theorem pullback_comp {X T T' T'' : Over S} {d : ℕ} (p : Point X d T)
    (h : T' ⟶ T) (k : T'' ⟶ T') :
    (p.pullback h).pullback k = p.pullback (k ≫ h) := by
  have hmap : fiberMap X (k ≫ h) = fiberMap X k ≫ fiberMap X h := by
    apply CategoryTheory.Limits.pullback.hom_ext
    · simp [Category.assoc, fiberMap_fst]
    · simp only [Category.assoc, fiberMap_snd, Over.comp_left]
      rw [← Category.assoc (fiberMap X k), fiberMap_snd, Category.assoc]
  have hideal : ((p.pullback h).pullback k).ideal = (p.pullback (k ≫ h)).ideal := by
    simp only [pullback_ideal, hmap, Scheme.IdealSheafData.comap_comp]
  generalize (p.pullback h).pullback k = q at hideal ⊢
  generalize p.pullback (k ≫ h) = r at hideal ⊢
  cases q
  cases r
  cases hideal
  rfl

end Point

/-- The maps defining the Hilbert functor preserve identity morphisms. -/
theorem functor_map_id (X : Over S) (d : ℕ) (T : (Over S)ᵒᵖ) :
    TypeCat.ofHom (fun p : Point X d T.unop ↦ p.pullback (𝟙 T).unop) =
      𝟙 (Point X d T.unop) := by
  apply ConcreteCategory.hom_ext
  intro p
  exact Point.pullback_id p

/-- The maps defining the Hilbert functor preserve composition. -/
theorem functor_map_comp (X : Over S) (d : ℕ) {T T' T'' : (Over S)ᵒᵖ}
    (h : T ⟶ T') (k : T' ⟶ T'') :
    TypeCat.ofHom (fun p : Point X d T.unop ↦ p.pullback (h ≫ k).unop) =
      TypeCat.ofHom (fun p : Point X d T.unop ↦ p.pullback h.unop) ≫
        TypeCat.ofHom (fun p : Point X d T'.unop ↦ p.pullback k.unop) := by
  apply ConcreteCategory.hom_ext
  intro p
  exact (Point.pullback_comp p h.unop k.unop).symm

/-- The Hilbert functor assigning to `T ⟶ S` the degree-`d` finite locally free closed
subschemes of `X ×ₛ T`. -/
def functor (X : Over S) (d : ℕ) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Point X d T.unop
  map {T T'} h := TypeCat.ofHom (fun p : Point X d T.unop ↦ p.pullback h.unop)
  map_id := functor_map_id X d
  map_comp := functor_map_comp X d

/-- Evaluating the Hilbert functor at `T` gives the type of degree-`d` Hilbert points over `T`. -/
theorem functor_obj (X : Over S) (d : ℕ) (T : Over S) :
    (functor X d).obj (op T) = Point X d T := rfl

/-- The Hilbert functor acts on a morphism by scheme-theoretic base change. -/
theorem functor_map (X : Over S) (d : ℕ) {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (functor X d).map h =
      TypeCat.ofHom (fun p : Point X d T.unop ↦ p.pullback h.unop) := rfl

end AlgebraicGeometry.Hilbert
