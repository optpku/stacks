module

public import ReasLib.AlgebraicGeometry.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.Hilbert.AddPoint
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.FiniteEvaluation

/-!
# Inverting the structure morphism of a degree-one Hilbert point

A rank-one algebra is its base ring via its specified algebra map. Applying this
on an affine cover proves that every finite locally free morphism of rank one is
an isomorphism. In particular, the structure morphism of a degree-one Hilbert
point has a canonical inverse, over arbitrary base and test schemes.
For separated `X/S`, graphs and these inverses give mutually inverse maps
between morphisms to `X` and degree-one Hilbert points, compatible with base change.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally free morphism of rank one is an isomorphism: on a local
rank-one basis, the specified map of section algebras is bijective. -/
theorem IsFiniteLocallyFreeOfRank.isIso_of_rank_one
    {Y T : Scheme.{u}} (f : Y ⟶ T) (h : IsFiniteLocallyFreeOfRank f 1) :
    IsIso f := by
  classical
  letI : IsFiniteLocallyFreeOfRank f 1 := h
  letI : ∀ U : T.Opens,
      HasWeakSheafify ((Opens.grothendieckTopology T).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  letI : ∀ U : T.Opens,
      ((Opens.grothendieckTopology T).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨q, hq⟩ := h.pushforward_isFiniteLocallyFreeOfRank.exists_rank_data
  letI := hq
  let A := {V : T.affineOpens // ∃ i : q.I, (V : T.Opens) ≤ q.X i}
  have hqcover : (⨆ i, q.X i) = ⊤ := by
    simpa only [Opens.coversTop_iff, IsOpenCover] using q.coversTop
  have hcover : (⨆ V : A, (V.1 : T.Opens)) = ⊤ := by
    apply top_le_iff.mp
    intro t _
    have ht : t ∈ ⨆ i, q.X i := by rw [hqcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ht
    obtain ⟨V, hV, htV, hVi⟩ := exists_isAffineOpen_mem_and_subset hi
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVi⟩, htV⟩
  apply HasAffineProperty.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (fun V : A ↦ V.1) hcover
  intro V
  obtain ⟨i, hVi⟩ := V.2
  obtain ⟨e⟩ := hq.equivFin i
  letI : Finite (q.generators i).I := Finite.of_equiv (Fin 1) e.symm
  letI : (q.generators i).IsFiniteType := ⟨inferInstance⟩
  letI : Algebra (Γ(T, V.1)) (Γ(Y, f ⁻¹ᵁ V.1)) := (f.app V.1).hom.toAlgebra
  let b := ((q.generators i).basis
    (Opposite.op (Over.mk (homOfLE hVi)))).reindex e
  have hmap : Function.Bijective (f.app V.1).hom :=
    bijective_algebraMap_of_linearEquiv
      (b.repr ≪≫ₗ Finsupp.uniqueLinearEquiv _ _ (0 : Fin 1)).symm
  haveI : IsIso (f.app V.1) := (ConcreteCategory.isIso_iff_bijective _).mpr hmap
  refine ⟨V.1.2.preimage f, ?_⟩
  have htop : (f ∣_ V.1).appTop =
      V.1.1.topIso.hom ≫ f.app V.1 ≫ (f ⁻¹ᵁ V.1).topIso.inv := by
    simpa [Scheme.Hom.resLE, Scheme.Hom.app_eq_appLE] using
      (Scheme.Hom.resLE_app_top f (U := V.1) (V := f ⁻¹ᵁ V.1) le_rfl)
  rw [htop]
  infer_instance

namespace Hilbert.Point

variable {S : Scheme.{u}} {X T : Over S}

/-- The specified structure morphism of a degree-one Hilbert point is invertible. -/
theorem structureMap_isIso (p : Point X 1 T) : IsIso p.structureMap :=
  p.finiteLocallyFree.isIso_of_rank_one p.structureMap

/-- The canonical isomorphism has exactly `p.structureMap` as its forward map. -/
def structureIso (p : Point X 1 T) : p.ideal.subscheme ≅ T.left :=
  @asIso _ _ _ _ p.structureMap p.structureMap_isIso

@[simp]
theorem structureIso_hom (p : Point X 1 T) :
    p.structureIso.hom = p.structureMap := rfl

/-- The inverse of the fixed structure morphism, using its proved invertibility. -/
def structureMapInv (p : Point X 1 T) : T.left ⟶ p.ideal.subscheme :=
  p.structureIso.inv

@[simp]
theorem structureMap_comp_inv (p : Point X 1 T) :
    p.structureMap ≫ p.structureMapInv = 𝟙 p.ideal.subscheme :=
  p.structureIso.hom_inv_id

@[simp]
theorem inv_comp_structureMap (p : Point X 1 T) :
    p.structureMapInv ≫ p.structureMap = 𝟙 T.left :=
  p.structureIso.inv_hom_id

/-- The inverse followed by the closed immersion is a section of the second projection. -/
@[simp]
theorem structureMapInv_subschemeι_snd (p : Point X 1 T) :
    p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.snd X.hom T.hom = 𝟙 T.left :=
  p.inv_comp_structureMap

/-- The inverse of the structure morphism is characterized by its section property. -/
theorem structureMapInv_unique (p : Point X 1 T) (g : T.left ⟶ p.ideal.subscheme)
    (hg : g ≫ p.structureMap = 𝟙 T.left) : g = p.structureMapInv := by
  calc
    g = g ≫ (p.structureMap ≫ p.structureMapInv) := by rw [p.structureMap_comp_inv]; simp
    _ = p.structureMapInv := by rw [← Category.assoc, hg]; simp

/-- The morphism to `X` obtained from a degree-one Hilbert point. No separation
hypothesis is needed in this direction. -/
def toSection (p : Point X 1 T) : T ⟶ X :=
  Over.homMk (p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.fst X.hom T.hom) (by
    calc
      (p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.fst X.hom T.hom) ≫ X.hom =
          (p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.snd X.hom T.hom) ≫ T.hom := by
        simp only [Category.assoc, pullback.condition]
      _ = T.hom := by rw [p.structureMapInv_subschemeι_snd, Category.id_comp])

@[simp]
theorem toSection_left (p : Point X 1 T) :
    p.toSection.left =
      p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.fst X.hom T.hom := rfl

/-- The graph of the recovered section is the original closed immersion,
parametrized by the inverse of its structure morphism. -/
theorem sectionGraph_toSection (p : Point X 1 T) :
    Hilbert.sectionGraph p.toSection = p.structureMapInv ≫ p.ideal.subschemeι := by
  apply pullback.hom_ext
  · simpa only [Category.assoc] using
      (Hilbert.sectionGraph_fst p.toSection).trans p.toSection_left
  · simpa only [Category.assoc] using
      (Hilbert.sectionGraph_snd p.toSection).trans p.structureMapInv_subschemeι_snd.symm

set_option backward.isDefEq.respectTransparency false in
/-- Recovering a section from its graph Hilbert point gives the original section. -/
@[simp]
theorem toSection_ofSection [IsSeparated X.hom] (x : T ⟶ X) :
    (ofSection x).toSection = x := by
  have h : (Hilbert.sectionGraph x).toImage = (ofSection x).structureMapInv := by
    apply structureMapInv_unique (ofSection x)
    change (Hilbert.sectionGraph x).toImage ≫
      (Hilbert.sectionGraph x).imageι ≫ pullback.snd X.hom T.hom = 𝟙 T.left
    rw [Scheme.Hom.toImage_imageι_assoc, Hilbert.sectionGraph_snd]
  apply Over.OverMorphism.ext
  change (ofSection x).structureMapInv ≫
    (Hilbert.sectionIdeal x).subschemeι ≫ pullback.fst X.hom T.hom = x.left
  rw [← h]
  change (Hilbert.sectionGraph x).toImage ≫
    (Hilbert.sectionGraph x).imageι ≫ pullback.fst X.hom T.hom = x.left
  rw [Scheme.Hom.toImage_imageι_assoc, Hilbert.sectionGraph_fst]

/-- The recovered section cuts out exactly the original ideal sheaf. -/
theorem sectionIdeal_toSection (p : Point X 1 T) :
    Hilbert.sectionIdeal p.toSection = p.ideal := by
  letI : IsIso p.structureMap := p.structureMap_isIso
  letI : IsIso p.structureMapInv := p.structureIso.isIso_inv
  rw [Hilbert.sectionIdeal, sectionGraph_toSection,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

/-- Taking the graph of the recovered section gives the original Hilbert point. -/
@[simp]
theorem ofSection_toSection [IsSeparated X.hom] (p : Point X 1 T) :
    ofSection p.toSection = p := by
  have h : (ofSection p.toSection).ideal = p.ideal := p.sectionIdeal_toSection
  generalize ofSection p.toSection = q at *
  cases p
  cases q
  cases h
  rfl

/-- The explicit inverse direction commutes with arbitrary changes of test scheme. -/
theorem toSection_pullback {T' : Over S} (p : Point X 1 T) (h : T' ⟶ T) :
    (p.pullback h).toSection = h ≫ p.toSection := by
  let c : (p.pullback h).ideal.subscheme ⟶ p.ideal.subscheme :=
    (p.ideal.comapIso (Hilbert.fiberMap X h)).hom ≫
      pullback.snd (Hilbert.fiberMap X h) p.ideal.subschemeι
  have hc : c ≫ p.ideal.subschemeι =
      (p.pullback h).ideal.subschemeι ≫ Hilbert.fiberMap X h := by
    dsimp [c, pullback]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
  have hs : c ≫ p.structureMap = (p.pullback h).structureMap ≫ h.left := by
    change c ≫ p.ideal.subschemeι ≫ pullback.snd X.hom T.hom = _
    rw [← Category.assoc, hc, Category.assoc, Hilbert.fiberMap_snd]
    rfl
  have hi : (p.pullback h).structureMapInv ≫ c = h.left ≫ p.structureMapInv := by
    letI : IsIso p.structureMap := p.structureMap_isIso
    apply (cancel_mono p.structureMap).mp
    rw [Category.assoc, hs, ← Category.assoc, inv_comp_structureMap,
      Category.id_comp, Category.assoc, inv_comp_structureMap, Category.comp_id]
  apply Over.OverMorphism.ext
  change (p.pullback h).structureMapInv ≫ (p.pullback h).ideal.subschemeι ≫
      pullback.fst X.hom T'.hom =
    h.left ≫ p.structureMapInv ≫ p.ideal.subschemeι ≫ pullback.fst X.hom T.hom
  rw [← Hilbert.fiberMap_fst X h]
  calc
    _ = (p.pullback h).structureMapInv ≫
        ((p.pullback h).ideal.subschemeι ≫ Hilbert.fiberMap X h) ≫
          pullback.fst X.hom T.hom := by simp only [Category.assoc]
    _ = (p.pullback h).structureMapInv ≫ (c ≫ p.ideal.subschemeι) ≫
          pullback.fst X.hom T.hom := by rw [← hc]
    _ = (h.left ≫ p.structureMapInv) ≫ p.ideal.subschemeι ≫
          pullback.fst X.hom T.hom := by simp only [← Category.assoc, hi]
    _ = _ := by simp only [Category.assoc]

/-- The correspondence uses the graph construction in the forward direction and
the inverse of the specified structure morphism in the reverse direction. -/
def sectionEquiv [IsSeparated X.hom] : (T ⟶ X) ≃ Point X 1 T where
  toFun := ofSection
  invFun := toSection
  left_inv := toSection_ofSection
  right_inv := ofSection_toSection

/-- The forward direction of the correspondence commutes with base change. -/
theorem sectionEquiv_pullback [IsSeparated X.hom] {T' : Over S}
    (x : T ⟶ X) (h : T' ⟶ T) :
    (sectionEquiv x).pullback h = sectionEquiv (h ≫ x) :=
  ofSection_pullback x h

end Hilbert.Point

namespace Hilbert

variable {S : Scheme.{u}}

/-- For a separated scheme over an arbitrary base, the degree-one Hilbert
functor is represented by `X` itself, using graphs and the inverse of the
specified structure morphism. -/
def rankOneRepresentableBy (X : Over S) [IsSeparated X.hom] :
    (functor X 1).RepresentableBy X where
  homEquiv := Point.sectionEquiv
  homEquiv_comp f g := (Point.ofSection_pullback g f).symm

/-- The forward representing map sends a morphism to its graph Hilbert point. -/
@[simp]
theorem rankOneRepresentableBy_homEquiv (X : Over S) [IsSeparated X.hom]
    {T : Over S} (x : T ⟶ X) :
    (rankOneRepresentableBy X).homEquiv x = Point.ofSection x := rfl

/-- The inverse representing map recovers the section using the inverse of
the Hilbert point's specified structure morphism. -/
@[simp]
theorem rankOneRepresentableBy_homEquiv_symm (X : Over S) [IsSeparated X.hom]
    {T : Over S} (p : Point X 1 T) :
    (rankOneRepresentableBy X).homEquiv.symm p = p.toSection := rfl

end Hilbert

end AlgebraicGeometry
